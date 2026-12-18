-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Topology.Irreducible

/-!
# Passing to an iterate `f^k`

This file proves the iterate part of Lemma 2.1:

* `lemma_2_1_ii_seq_proof`: for `k ≥ 1` and `λ > 0`, the sequence `(u⁺_n)^{1/n}` tends to `λ`
  exactly when, for every residue `j < k`, the sequence `(u⁺_{km+j})^{1/m}` tends to `λ^k`.
  Along `n = km + j` one has `(u⁺_n)^{1/m} = ((u⁺_n)^{1/n})^{n/m}` with `n/m → k`.
* `lemma_2_1_ii_dense_proof`: on an irreducible space, if `f` is continuous and surjective and
  the forward `f`-orbit of `P` is dense, then every forward `f^k`-orbit of `f^j(P)` is dense.
  The `f`-orbit is the union of the `k` sets `{f^{km+i}(P)}`, so one of them is dense; applying
  a suitable iterate of `f` moves it into any other one.
* `lemma_2_1_ii_proof`: the two combined, for the orbit heights `n ↦ h(f^n(P))`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## The sequence statement -/

theorem h2_hplus_nonneg (x : ℝ) : 0 ≤ hplus x :=
  le_trans zero_le_one (le_max_left _ _)

/-- For `x ≥ 0` and `a ≠ 0`: `x ^ b⁻¹ = (x ^ a⁻¹) ^ (a * b⁻¹)`. -/
theorem h2_rpow_inv_eq {x : ℝ} (hx : 0 ≤ x) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    x ^ b⁻¹ = (x ^ a⁻¹) ^ (a * b⁻¹) := by
  rw [← Real.rpow_mul hx, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

/-- `(k m + j) / m → k` as `m → ∞`. -/
theorem h2_tendsto_ratio (k j : ℕ) :
    Tendsto (fun m : ℕ => ((k * m + j : ℕ) : ℝ) * (m : ℝ)⁻¹) atTop (𝓝 (k : ℝ)) := by
  have hlim : Tendsto (fun m : ℕ => (k : ℝ) + (j : ℝ) * (m : ℝ)⁻¹) atTop
      (𝓝 ((k : ℝ) + (j : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  push_cast
  rw [add_mul, mul_assoc, mul_inv_cancel₀ hm', mul_one]

/-- Along one residue class `n = k m + j`, the root sequence of `u` tends to `λ` exactly when the
root sequence of `m ↦ u (k m + j)` tends to `λ ^ k`. -/
theorem h2_residue_iff (u : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (j : ℕ) :
    Tendsto (fun m => rootSeq u (k * m + j)) atTop (𝓝 lam) ↔
      HasArithDeg (fun m => u (k * m + j)) (lam ^ k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio := h2_tendsto_ratio k j
  constructor
  · intro hu
    have hlim := hu.rpow hratio (Or.inl hlam.ne')
    rw [Real.rpow_natCast] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hkm : 0 < k * m := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hm)
    have hn : ((k * m + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (h2_rpow_inv_eq (h2_hplus_nonneg _) hn _).symm
  · intro hv
    have hinv : Tendsto (fun m : ℕ => (((k * m + j : ℕ) : ℝ) * (m : ℝ)⁻¹)⁻¹) atTop
        (𝓝 (k : ℝ)⁻¹) := hratio.inv₀ hk0
    have hlim := hv.rpow hinv (Or.inl (pow_pos hlam k).ne')
    rw [Real.pow_rpow_inv_natCast hlam.le (by omega)] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hexp : (((k * m + j : ℕ) : ℝ) * (m : ℝ)⁻¹)⁻¹ = (m : ℝ) * ((k * m + j : ℕ) : ℝ)⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    simp only [rootSeq]
    rw [hexp]
    exact (h2_rpow_inv_eq (h2_hplus_nonneg _) hm' _).symm

/-- A sequence tends to `x` exactly when its restriction to every residue class mod `k` does. -/
theorem h2_tendsto_iff_residues {α : Type*} [TopologicalSpace α] (a : ℕ → α) (k : ℕ)
    (hk : 1 ≤ k) (x : α) :
    Tendsto a atTop (𝓝 x) ↔ ∀ j < k, Tendsto (fun m => a (k * m + j)) atTop (𝓝 x) := by
  constructor
  · intro ha j _
    refine ha.comp (tendsto_atTop_mono (fun m => ?_) tendsto_id)
    have : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
    simp only [id]
    omega
  · intro hres
    rw [tendsto_iff_forall_eventually_mem]
    intro s hs
    have hall : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k, a (k * m + j) ∈ s :=
      (Finset.range k).eventually_all.mpr fun j hj =>
        (tendsto_iff_forall_eventually_mem.mp (hres j (Finset.mem_range.mp hj))) s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall
    refine eventually_atTop.mpr ⟨k * N, fun n hn => ?_⟩
    have hdiv : N ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hn)
    have hmem := hN (n / k) hdiv (n % k) (Finset.mem_range.mpr (Nat.mod_lt n (by omega)))
    rwa [Nat.div_add_mod] at hmem

/-- Lemma 2.1(2), sequence form. -/
theorem lemma_2_1_ii_seq_proof (u : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    HasArithDeg u lam ↔ ∀ j < k, HasArithDeg (fun m => u (k * m + j)) (lam ^ k) := by
  rw [HasArithDeg, h2_tendsto_iff_residues (rootSeq u) k hk lam]
  exact forall₂_congr fun j _ => h2_residue_iff u k hk lam hlam j

/-! ## The density statement -/

theorem h2_iterate_apply {X : Type*} (f : X → X) (P : X) (k m j : ℕ) :
    (f^[k])^[m] (f^[j] P) = f^[k * m + j] P := by
  rw [← Function.iterate_mul, ← Function.iterate_add_apply]

/-- If the `f`-orbit of `P` is dense in an irreducible space, then for `k ≥ 1` one of the sets
`{f^{km+i}(P) : m ∈ ℕ}`, `i < k`, is dense. -/
theorem h2_exists_dense_residue {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    (f : X → X) (P : X) (k : ℕ) (hk : 1 ≤ k) (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    ∃ i < k, Dense (Set.range fun m : ℕ => f^[k * m + i] P) := by
  have horbit : (Set.range fun n : ℕ => f^[n] P) ⊆
      ⋃ i < k, Set.range fun m : ℕ => f^[k * m + i] P := by
    rintro _ ⟨n, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨n % k, Nat.mod_lt n (by omega), n / k, ?_⟩
    simp only [Nat.div_add_mod]
  have hcover : (Set.univ : Set X) ⊆
      ⋃ i < k, closure (Set.range fun m : ℕ => f^[k * m + i] P) := by
    rw [← closure_iUnion₂_lt_nat]
    exact hdense.closure_eq.symm.subset.trans (closure_mono horbit)
  have hirr := IrreducibleSpace.isIrreducible_univ X
  rw [isIrreducible_iff_sUnion_isClosed] at hirr
  obtain ⟨z, hz, hsub⟩ := hirr
    ((Finset.range k).image fun i => closure (Set.range fun m : ℕ => f^[k * m + i] P))
    (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact isClosed_closure)
    (by simpa [Set.sUnion_image] using hcover)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨i, Finset.mem_range.mp hi, dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset hsub)⟩

/-- Pushing a dense residue set forward by `f^[j + k - i]` gives density of every residue set. -/
theorem h2_dense_shift {X : Type*} [TopologicalSpace X] (f : X → X) (hf : Continuous f)
    (hsurj : Function.Surjective f) (P : X) (k i : ℕ) (hi : i < k)
    (hdense : Dense (Set.range fun m : ℕ => f^[k * m + i] P)) (j : ℕ) :
    Dense (Set.range fun m : ℕ => f^[k * m + j] P) := by
  have himage : f^[j + k - i] '' (Set.range fun m : ℕ => f^[k * m + i] P) ⊆
      Set.range fun m : ℕ => f^[k * m + j] P := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m + 1, ?_⟩
    simp only [← Function.iterate_add_apply]
    congr 1
    rw [Nat.mul_succ]
    omega
  rw [dense_iff_closure_eq]
  refine Set.eq_univ_of_univ_subset ?_
  calc Set.univ = f^[j + k - i] '' closure (Set.range fun m : ℕ => f^[k * m + i] P) := by
        rw [hdense.closure_eq, Set.image_univ_of_surjective (hsurj.iterate _)]
    _ ⊆ closure (f^[j + k - i] '' Set.range fun m : ℕ => f^[k * m + i] P) :=
        image_closure_subset_closure_image (hf.iterate _)
    _ ⊆ closure (Set.range fun m : ℕ => f^[k * m + j] P) := closure_mono himage

/-- Lemma 2.1(2), density step. -/
theorem lemma_2_1_ii_dense_proof {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    (f : X → X) (hf : Continuous f) (hsurj : Function.Surjective f) (P : X) (k : ℕ)
    (hk : 1 ≤ k) (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) (j : ℕ) :
    Dense (Set.range fun m : ℕ => (f^[k])^[m] (f^[j] P)) := by
  obtain ⟨i, hi, hdi⟩ := h2_exists_dense_residue f P k hk hdense
  have hfun : (fun m : ℕ => (f^[k])^[m] (f^[j] P)) = fun m : ℕ => f^[k * m + j] P :=
    funext fun m => h2_iterate_apply f P k m j
  rw [hfun]
  exact h2_dense_shift f hf hsurj P k i hi hdi j

/-! ## The iterate statement -/

theorem h2_orbitHeight_iterate {X : Type*} (f : X → X) (h : X → ℝ) (P : X) (k j : ℕ) :
    orbitHeight (f^[k]) h (f^[j] P) = fun m => orbitHeight f h P (k * m + j) := by
  funext m
  simp only [orbitHeight]
  rw [h2_iterate_apply]

/-- Lemma 2.1(2): iterate invariance of the conjecture `α_f(P) = λ`. -/
theorem lemma_2_1_ii_proof {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] (f : X → X)
    (hf : Continuous f) (hsurj : Function.Surjective f) (h : X → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ P : X, Dense (Set.range fun n : ℕ => f^[n] P) → HasArithDeg (orbitHeight f h P) lam) ↔
      (∀ Q : X, Dense (Set.range fun n : ℕ => (f^[k])^[n] Q) →
        HasArithDeg (orbitHeight (f^[k]) h Q) (lam ^ k)) := by
  constructor
  · intro H Q hQ
    have hQf : Dense (Set.range fun n : ℕ => f^[n] Q) := by
      refine Dense.mono ?_ hQ
      rintro _ ⟨n, rfl⟩
      exact ⟨k * n, by simp only [Function.iterate_mul]⟩
    have hseq := (lemma_2_1_ii_seq_proof _ k hk lam hlam).mp (H Q hQf) 0 (by omega)
    have e := h2_orbitHeight_iterate f h Q k 0
    rw [Function.iterate_zero_apply] at e
    rw [e]
    exact hseq
  · intro H P hP
    refine (lemma_2_1_ii_seq_proof _ k hk lam hlam).mpr fun j _ => ?_
    rw [← h2_orbitHeight_iterate]
    exact H _ (lemma_2_1_ii_dense_proof f hf hsurj P k hk hP j)

end KawaguchiSilverman
