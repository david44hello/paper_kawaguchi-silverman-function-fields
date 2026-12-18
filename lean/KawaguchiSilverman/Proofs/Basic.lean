-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Elementary properties of arithmetic degrees

This file proves the basic facts about the arithmetic degree of a height sequence `u`:

* the degree `λ` exists exactly when the upper degree is at most `λ` and the lower degree is at
  least `λ`;
* the lower degree is always at least `1` (because `u⁺ ≥ 1`), so an upper bound `1` forces the
  degree to exist and equal `1`;
* if `v_n ≤ m u_n + c` with `m > 0` (the orbit heights under an equivariant map), then the lower
  degree of `u` is at least that of `v`, and the upper degree of `v` is at most that of `u`; when
  the bound goes both ways, the two degrees exist together and agree;
* for a split product, the degree of the product orbit is the maximum of the factor degrees.

The key estimate: if `v⁺_n ≤ K u⁺_n` with `K > 0`, then `(v⁺_n)^{1/n} ≤ K^{1/n} (u⁺_n)^{1/n}`,
and `K^{1/n} → 1`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-- `h⁺ > 0`. -/
theorem h1_hplus_pos (x : ℝ) : 0 < hplus x :=
  lt_of_lt_of_le one_pos (le_max_left _ _)

/-- Every term of `(u⁺_n)^{1/n}` is at least `1`. -/
theorem h1_one_le_rootSeq (u : ℕ → ℝ) (n : ℕ) : 1 ≤ rootSeq u n :=
  Real.one_le_rpow (le_max_left _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- For `K > 0`, `K^{1/n} → 1`. -/
theorem h1_tendsto_rpow_inv (K : ℝ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => K ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := K)).rpow (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Or.inl hK.ne')
  simpa using h

/-- If `v⁺_n ≤ K u⁺_n` with `K ≥ 0`, then `(v⁺_n)^{1/n} ≤ K^{1/n} (u⁺_n)^{1/n}`. -/
theorem h1_rootSeq_le (u v : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (h : hplus (v n) ≤ K * hplus (u n)) :
    rootSeq v n ≤ K ^ ((n : ℝ)⁻¹) * rootSeq u n := by
  have hz : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc hplus (v n) ^ ((n : ℝ)⁻¹) ≤ (K * hplus (u n)) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (h1_hplus_pos _).le h hz
    _ = K ^ ((n : ℝ)⁻¹) * hplus (u n) ^ ((n : ℝ)⁻¹) :=
        Real.mul_rpow hK (h1_hplus_pos _).le

/-- If `a ≤ m b + c` with `m > 0`, then `a⁺ ≤ (1 + m + |c|) b⁺`. -/
theorem h1_hplus_le (a b m c : ℝ) (hm : 0 < m) (h : a ≤ m * b + c) :
    hplus a ≤ (1 + m + |c|) * hplus b := by
  have hb1 : 1 ≤ hplus b := le_max_left _ _
  have hbb : b ≤ hplus b := le_max_right _ _
  have hc : c ≤ |c| := le_abs_self c
  have hc0 : 0 ≤ |c| := abs_nonneg c
  have hmb : m * b ≤ m * hplus b := mul_le_mul_of_nonneg_left hbb hm.le
  have hcb : |c| * 1 ≤ |c| * hplus b := mul_le_mul_of_nonneg_left hb1 hc0
  have hmb1 : m * 1 ≤ m * hplus b := mul_le_mul_of_nonneg_left hb1 hm.le
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

/-- Transfer of the upper degree bound along `v⁺_n ≤ K u⁺_n`. -/
theorem h1_upper_transfer (u v : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, hplus (v n) ≤ K * hplus (u n)) (lam : ℝ)
    (hu : UpperDegLE u lam) : UpperDegLE v lam := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => K ^ ((n : ℝ)⁻¹) * (lam + ε / 2)) atTop
      (𝓝 (1 * (lam + ε / 2))) := (h1_tendsto_rpow_inv K hK).mul_const _
  have hlt : 1 * (lam + ε / 2) < lam + ε := by linarith
  filter_upwards [hlim.eventually_lt_const hlt, h, hu (ε / 2) (half_pos hε)] with n h1 h2 h3
  calc rootSeq v n ≤ K ^ ((n : ℝ)⁻¹) * rootSeq u n := h1_rootSeq_le u v K hK.le n h2
    _ ≤ K ^ ((n : ℝ)⁻¹) * (lam + ε / 2) :=
        mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hK.le _)
    _ ≤ lam + ε := h1.le

/-- Transfer of the lower degree bound along `v⁺_n ≤ K u⁺_n`. -/
theorem h1_lower_transfer (u v : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, hplus (v n) ≤ K * hplus (u n)) (lam : ℝ)
    (hv : LowerDegGE v lam) : LowerDegGE u lam := by
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => (lam - ε / 2) / K ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 ((lam - ε / 2) / 1)) :=
    tendsto_const_nhds.div (h1_tendsto_rpow_inv K hK) one_ne_zero
  have hlt : lam - ε < (lam - ε / 2) / 1 := by rw [div_one]; linarith
  filter_upwards [hlim.eventually_const_lt hlt, h, hv (ε / 2) (half_pos hε)] with n h1 h2 h3
  have hpos : 0 < K ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hK _
  have h4 : lam - ε / 2 ≤ K ^ ((n : ℝ)⁻¹) * rootSeq u n :=
    h3.trans (h1_rootSeq_le u v K hK.le n h2)
  have h5 : (lam - ε / 2) / K ^ ((n : ℝ)⁻¹) ≤ rootSeq u n := by
    rw [div_le_iff₀ hpos, mul_comm]; exact h4
  linarith

/-- Section 1: the arithmetic degree is `λ` iff the upper degree is `≤ λ` and the lower is
`≥ λ`. -/
theorem sec1_hasArithDeg_iff_proof (u : ℕ → ℝ) (lam : ℝ) :
    HasArithDeg u lam ↔ UpperDegLE u lam ∧ LowerDegGE u lam := by
  unfold HasArithDeg UpperDegLE LowerDegGE
  rw [Metric.tendsto_nhds]
  constructor
  · intro h
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · filter_upwards [h ε hε] with n hn
      rw [Real.dist_eq, abs_lt] at hn
      linarith [hn.2]
    · filter_upwards [h ε hε] with n hn
      rw [Real.dist_eq, abs_lt] at hn
      linarith [hn.1]
  · rintro ⟨hup, hlow⟩ ε hε
    filter_upwards [hup (ε / 2) (half_pos hε), hlow (ε / 2) (half_pos hε)] with n h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- If both comparisons `v⁺ ≤ K u⁺` and `u⁺ ≤ K' v⁺` hold eventually, the degree of `u` passes
to `v`. -/
theorem h1_hasArithDeg_transfer (u v : ℕ → ℝ) (K K' : ℝ) (hK : 0 < K) (hK' : 0 < K')
    (h : ∀ᶠ n in atTop, hplus (v n) ≤ K * hplus (u n))
    (h' : ∀ᶠ n in atTop, hplus (u n) ≤ K' * hplus (v n)) (lam : ℝ)
    (hu : HasArithDeg u lam) : HasArithDeg v lam := by
  rw [sec1_hasArithDeg_iff_proof] at hu ⊢
  exact ⟨h1_upper_transfer u v K hK h lam hu.1, h1_lower_transfer v u K' hK' h' lam hu.2⟩

/-- Lemma 2.1(1), lower bound: `α̲ ≥ 1`. -/
theorem lemma_2_1_i_lower_proof (u : ℕ → ℝ) : LowerDegGE u 1 := fun ε hε =>
  Eventually.of_forall fun n => by linarith [h1_one_le_rootSeq u n]

/-- Lemma 2.1(1), the case `λ₁ = 1`. -/
theorem lemma_2_1_i_proof (u : ℕ → ℝ) (lam1 : ℝ) (hup : UpperDegLE u lam1) (hlam : lam1 = 1) :
    HasArithDeg u lam1 := by
  subst hlam
  exact (sec1_hasArithDeg_iff_proof u 1).2 ⟨hup, lemma_2_1_i_lower_proof u⟩

/-- Along an equivariant map, the orbit heights downstairs are heights of images of the orbit. -/
theorem h1_orbit_semiconj {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hY : Y → ℝ) (P : X) (n : ℕ) :
    orbitHeight fY hY (π P) n = hY (π (f^[n] P)) := by
  have hsc : Function.Semiconj π f fY := hequiv
  unfold orbitHeight
  rw [(hsc.iterate_right n) P]

/-- For an equivariant map with `h_Y ∘ π ≤ m h_X + c`, orbit heights compare as `v⁺ ≤ K u⁺`. -/
theorem h1_orbit_compare {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c : ℝ) (hm : 0 < m)
    (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c) (P : X) :
    ∀ᶠ n in atTop, hplus (orbitHeight fY hY (π P) n) ≤
      (1 + m + |c|) * hplus (orbitHeight f hX P n) :=
  Eventually.of_forall fun n => h1_hplus_le _ _ m c hm (by
    rw [h1_orbit_semiconj f fY π hequiv hY P n]
    exact hcomp _)

/-- For an equivariant map with `h_X ≤ m' h_Y ∘ π + c'`, orbit heights compare as `u⁺ ≤ K' v⁺`. -/
theorem h1_orbit_compare' {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m' c' : ℝ) (hm' : 0 < m')
    (hcomp' : ∀ Q, hX Q ≤ m' * hY (π Q) + c') (P : X) :
    ∀ᶠ n in atTop, hplus (orbitHeight f hX P n) ≤
      (1 + m' + |c'|) * hplus (orbitHeight fY hY (π P) n) :=
  Eventually.of_forall fun n => h1_hplus_le _ _ m' c' hm' (by
    rw [h1_orbit_semiconj f fY π hequiv hY P n]
    exact hcomp' _)

/-- `1 + m + |c| > 0` when `m > 0`. -/
theorem h1_const_pos (m c : ℝ) (hm : 0 < m) : 0 < 1 + m + |c| := by
  have := abs_nonneg c
  linarith

/-- Lemma 2.1(3) (equivariant morphisms). -/
theorem lemma_2_1_iii_proof {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c : ℝ) (hm : 0 < m)
    (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c) (P : X) (lam : ℝ) :
    (LowerDegGE (orbitHeight fY hY (π P)) lam → LowerDegGE (orbitHeight f hX P) lam) ∧
      (UpperDegLE (orbitHeight f hX P) lam → UpperDegLE (orbitHeight fY hY (π P)) lam) := by
  have hle := h1_orbit_compare f fY π hequiv hX hY m c hm hcomp P
  exact ⟨h1_lower_transfer _ _ _ (h1_const_pos m c hm) hle lam,
    h1_upper_transfer _ _ _ (h1_const_pos m c hm) hle lam⟩

/-- Lemma 2.1(3), finite `π`. -/
theorem lemma_2_1_iii_finite_proof {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c m' c' : ℝ) (hm : 0 < m)
    (hm' : 0 < m') (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c)
    (hcomp' : ∀ Q, hX Q ≤ m' * hY (π Q) + c') (P : X) (lam : ℝ) :
    HasArithDeg (orbitHeight f hX P) lam ↔ HasArithDeg (orbitHeight fY hY (π P)) lam := by
  have hle := h1_orbit_compare f fY π hequiv hX hY m c hm hcomp P
  have hle' := h1_orbit_compare' f fY π hequiv hX hY m' c' hm' hcomp' P
  have hK := h1_const_pos m c hm
  have hK' := h1_const_pos m' c' hm'
  exact ⟨h1_hasArithDeg_transfer _ _ _ _ hK hK' hle hle' lam,
    h1_hasArithDeg_transfer _ _ _ _ hK' hK hle' hle lam⟩

/-- Lemma 2.1(4), split products of curves. -/
theorem lemma_2_1_iv_product_proof (u u1 u2 : ℕ → ℝ) (d1 d2 m c : ℝ) (hm : 0 < m)
    (h1 : HasArithDeg u1 d1) (h2 : HasArithDeg u2 d2) (hc1 : ∀ n, u1 n ≤ m * u n + c)
    (hc2 : ∀ n, u2 n ≤ m * u n + c) (hup : UpperDegLE u (max d1 d2)) :
    HasArithDeg u (max d1 d2) := by
  have hK := h1_const_pos m c hm
  have hl1 : LowerDegGE u d1 :=
    h1_lower_transfer u u1 _ hK (Eventually.of_forall fun n => h1_hplus_le _ _ m c hm (hc1 n))
      d1 ((sec1_hasArithDeg_iff_proof u1 d1).1 h1).2
  have hl2 : LowerDegGE u d2 :=
    h1_lower_transfer u u2 _ hK (Eventually.of_forall fun n => h1_hplus_le _ _ m c hm (hc2 n))
      d2 ((sec1_hasArithDeg_iff_proof u2 d2).1 h2).2
  refine (sec1_hasArithDeg_iff_proof u _).2 ⟨hup, ?_⟩
  rcases max_choice d1 d2 with h | h <;> rw [h] <;> assumption

end KawaguchiSilverman
