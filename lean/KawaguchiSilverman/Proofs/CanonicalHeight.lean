-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Canonical heights and the height bound off the exceptional set

This file proves two facts about heights along an orbit.

* Canonical heights. Suppose `|h_D(f(Q)) - λ h_D(Q)| ≤ C₀ √(h_H⁺(Q))` for every point `Q`, and the
  orbit of `P` has upper arithmetic degree at most `λ₁`, with
  `λ₁ < λ²`. Then `h_D(fⁿ(P)) / λⁿ` converges to a limit `L`; the same quotient for `f(P)`
  converges to `λ L`; and if `L > 0` and `h_D ≤ m h_H + c` with `m > 0`, then the lower arithmetic
  degree of `P` is at least `λ`. The successive differences of `h_D(fⁿ(P)) / λⁿ` are bounded by a
  geometric sequence of ratio `√(λ₁ + δ) / λ < 1`, so the sequence is Cauchy.
* Height bound off the exceptional set. If `h_H` is bounded below and every point off `E` lies in
  one of finitely many sets `U_j` on which `h_H ≤ κ_j h_L + κ_j M_j √(h_H⁺) + γ_j` with `κ_j > 0`,
  then `h_H ≤ c₁ h_L + c₂` off `E` for some `c₁ > 0`. The square-root term is absorbed by the
  inequality `2ab ≤ a² + b²`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## Elementary facts about `hplus` and `rootSeq` -/

theorem h5_one_le_hplus (x : ℝ) : 1 ≤ hplus x := le_max_left _ _

theorem h5_le_hplus (x : ℝ) : x ≤ hplus x := le_max_right _ _

theorem h5_one_le_rootSeq (u : ℕ → ℝ) (n : ℕ) : 1 ≤ rootSeq u n :=
  Real.one_le_rpow (h5_one_le_hplus _) (inv_nonneg.2 (Nat.cast_nonneg n))

/-- An upper degree bound `λ₁` forces `1 ≤ λ₁`, since every term of `rootSeq` is at least one. -/
theorem h5_one_le_of_upperDegLE {u : ℕ → ℝ} {lam1 : ℝ} (hup : UpperDegLE u lam1) :
    1 ≤ lam1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hup ε hε).exists
  exact (h5_one_le_rootSeq u n).trans hn

/-- If `(u⁺_n)^{1/n} ≤ r` with `n ≠ 0`, then `u⁺_n ≤ rⁿ`. -/
theorem h5_hplus_le_pow {u : ℕ → ℝ} {r : ℝ} {n : ℕ} (hn : n ≠ 0) (h : rootSeq u n ≤ r) :
    hplus (u n) ≤ r ^ n := by
  have h0 : 0 ≤ hplus (u n) := zero_le_one.trans (h5_one_le_hplus _)
  calc hplus (u n) = rootSeq u n ^ n := (Real.rpow_inv_natCast_pow h0 hn).symm
    _ ≤ r ^ n := pow_le_pow_left₀ (zero_le_one.trans (h5_one_le_rootSeq u n)) h n

/-! ## Convergence of the normalized heights -/

/-- A real sequence whose successive distances are eventually bounded by a geometric sequence of
ratio `q < 1` converges. -/
theorem h5_tendsto_of_eventually_le_geometric {a : ℕ → ℝ} {C q : ℝ} {N : ℕ} (hq : q < 1)
    (h : ∀ n ≥ N, dist (a n) (a (n + 1)) ≤ C * q ^ n) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  have hc : CauchySeq (fun k => a (k + N)) := by
    refine cauchySeq_of_le_geometric q (C * q ^ N) hq fun k => ?_
    show dist (a (k + N)) (a (k + 1 + N)) ≤ C * q ^ N * q ^ k
    rw [show k + 1 + N = k + N + 1 by omega]
    calc dist (a (k + N)) (a (k + N + 1)) ≤ C * q ^ (k + N) := h (k + N) (Nat.le_add_left N k)
      _ = C * q ^ N * q ^ k := by rw [pow_add]; ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, (tendsto_add_atTop_iff_nat N).1 hL⟩

/-- The one-step difference of the normalized heights. -/
theorem h5_dist_eq {X : Type*} (f : X → X) (hD : X → ℝ) (lam : ℝ) (P : X) (hlam : 0 < lam)
    (n : ℕ) :
    dist (hD (f^[n] P) / lam ^ n) (hD (f^[n + 1] P) / lam ^ (n + 1)) =
      |hD (f (f^[n] P)) - lam * hD (f^[n] P)| / lam ^ (n + 1) := by
  have hpos : 0 < lam ^ (n + 1) := pow_pos hlam _
  rw [Real.dist_eq, Function.iterate_succ_apply', abs_sub_comm,
    ← abs_of_pos hpos, ← abs_div, abs_of_pos hpos]
  congr 1
  rw [pow_succ]
  field_simp

/-- The normalized heights `h_D(fⁿ(P)) / λⁿ` converge. -/
theorem h5_tendsto_ratio {X : Type*} (f : X → X) (hD hH : X → ℝ) (lam lam1 C0 : ℝ) (P : X)
    (hlam : 0 < lam) (hsq : lam1 < lam ^ 2)
    (hrec : ∀ Q, |hD (f Q) - lam * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hup : UpperDegLE (orbitHeight f hH P) lam1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L) := by
  set r := (lam1 + lam ^ 2) / 2 with hr
  have hr2 : r < lam ^ 2 := by rw [hr]; linarith
  have hev : ∀ᶠ n in atTop, rootSeq (orbitHeight f hH P) n ≤ r :=
    (hup (r - lam1) (by rw [hr]; linarith)).mono fun n hn => by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hr1 : 1 ≤ r := (h5_one_le_rootSeq _ N).trans (hN N le_rfl)
  have hq : Real.sqrt r / lam < 1 := by
    rw [div_lt_one hlam]
    exact (Real.sqrt_lt' hlam).2 hr2
  refine h5_tendsto_of_eventually_le_geometric (C := |C0| / lam) (N := N + 1) hq fun n hn => ?_
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < lam ^ (n + 1) := pow_pos hlam _
  have hbound : hplus (hH (f^[n] P)) ≤ r ^ n := h5_hplus_le_pow hn0 (hN n (by omega))
  have hsqrt : Real.sqrt (hplus (hH (f^[n] P))) ≤ Real.sqrt r ^ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨pow_nonneg (Real.sqrt_nonneg _) _, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by linarith)]
    exact hbound
  have hC : C0 * Real.sqrt (hplus (hH (f^[n] P))) ≤ |C0| * Real.sqrt r ^ n :=
    mul_le_mul (le_abs_self C0) hsqrt (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [h5_dist_eq f hD lam P hlam n]
  calc |hD (f (f^[n] P)) - lam * hD (f^[n] P)| / lam ^ (n + 1)
      ≤ |C0| * Real.sqrt r ^ n / lam ^ (n + 1) := by
        gcongr
        exact (hrec _).trans hC
    _ = |C0| / lam * (Real.sqrt r / lam) ^ n := by
        rw [div_pow, pow_succ]
        field_simp

/-- The normalized heights of `f(P)` converge to `λ` times those of `P`. -/
theorem h5_tendsto_shift {X : Type*} (f : X → X) (hD : X → ℝ) (lam L : ℝ) (P : X)
    (hlam : 0 < lam) (hL : Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => hD (f^[n] (f P)) / lam ^ n) atTop (𝓝 (lam * L)) := by
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hL).const_mul lam
  refine h1.congr fun n => ?_
  rw [← Function.iterate_succ_apply, pow_succ]
  field_simp

/-- A positive limit `L` of the normalized heights gives lower arithmetic degree at least `λ`,
when `h_D ≤ m h_H + c` with `m > 0`. -/
theorem h5_lowerDeg {X : Type*} (f : X → X) (hD hH : X → ℝ) (lam L m c : ℝ) (P : X)
    (hlam : 1 < lam) (hLpos : 0 < L) (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c)
    (hL : Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L)) :
    LowerDegGE (orbitHeight f hH P) lam := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  set K := L / (2 * m) with hK
  have hK0 : 0 < K := by positivity
  have hKL : K < L / m := by
    rw [hK, div_lt_div_iff₀ (by positivity) hm]
    nlinarith
  have hpow : Tendsto (fun n : ℕ => lam ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hlam
  have h1 : Tendsto (fun n : ℕ => (hD (f^[n] P) / lam ^ n - c / lam ^ n) / m) atTop
      (𝓝 (L / m)) := by
    simpa using (hL.sub (tendsto_const_nhds.div_atTop hpow)).div_const m
  have hev1 : ∀ᶠ n : ℕ in atTop, K < (hD (f^[n] P) / lam ^ n - c / lam ^ n) / m :=
    h1.eventually (lt_mem_nhds hKL)
  have h2 : Tendsto (fun n : ℕ => K ^ ((n : ℝ)⁻¹) * lam) atTop (𝓝 lam) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => K ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using Filter.Tendsto.rpow tendsto_const_nhds h0 (Or.inl hK0.ne')
    simpa using h3.mul_const lam
  intro ε hε
  have hev2 : ∀ᶠ n : ℕ in atTop, lam - ε < K ^ ((n : ℝ)⁻¹) * lam :=
    h2.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hev1, hev2, eventually_ne_atTop 0] with n hn1 hn2 hn0
  have hpos : 0 < lam ^ n := pow_pos hlam0 n
  have hbound : K * lam ^ n ≤ hplus (hH (f^[n] P)) := by
    have e : (hD (f^[n] P) / lam ^ n - c / lam ^ n) / m * lam ^ n = (hD (f^[n] P) - c) / m := by
      field_simp
    have h3 : (hD (f^[n] P) - c) / m ≤ hH (f^[n] P) := by
      rw [div_le_iff₀ hm]
      linarith [hdom (f^[n] P)]
    calc K * lam ^ n ≤ (hD (f^[n] P) / lam ^ n - c / lam ^ n) / m * lam ^ n :=
          mul_le_mul_of_nonneg_right hn1.le hpos.le
      _ = (hD (f^[n] P) - c) / m := e
      _ ≤ hH (f^[n] P) := h3
      _ ≤ hplus (hH (f^[n] P)) := h5_le_hplus _
  have hroot : K ^ ((n : ℝ)⁻¹) * lam ≤ rootSeq (orbitHeight f hH P) n := by
    have e : (K * lam ^ n) ^ ((n : ℝ)⁻¹) = K ^ ((n : ℝ)⁻¹) * lam := by
      rw [Real.mul_rpow hK0.le hpos.le, Real.pow_rpow_inv_natCast hlam0.le hn0]
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) hbound (inv_nonneg.2 (Nat.cast_nonneg n))
  linarith

theorem lemma_2_4_i_proof {X : Type*} (f : X → X) (hD hH : X → ℝ) (lam lam1 C0 : ℝ) (P : X)
    (hlam : 0 < lam) (hsq : lam1 < lam ^ 2)
    (hrec : ∀ Q, |hD (f Q) - lam * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hup : UpperDegLE (orbitHeight f hH P) lam1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => hD (f^[n] (f P)) / lam ^ n) atTop (𝓝 (lam * L)) ∧
      (0 < L → (∃ m c : ℝ, 0 < m ∧ ∀ Q, hD Q ≤ m * hH Q + c) →
        LowerDegGE (orbitHeight f hH P) lam) := by
  obtain ⟨L, hL⟩ := h5_tendsto_ratio f hD hH lam lam1 C0 P hlam hsq hrec hup
  refine ⟨L, hL, h5_tendsto_shift f hD lam L P hlam hL, fun hLpos hmc => ?_⟩
  obtain ⟨m, c, hm, hdom⟩ := hmc
  have h1 : 1 ≤ lam1 := h5_one_le_of_upperDegLE hup
  have hlam1 : 1 < lam := by nlinarith
  exact h5_lowerDeg f hD hH lam L m c P hlam1 hLpos hm hdom hL

/-! ## The height bound off the exceptional set -/

/-- On one set `U_j`: absorb the square-root term, then use the lower bound on `h_H` to pass from
the coefficient `2κ` to any larger coefficient `c₁`. -/
theorem h5_local_bound (x y b κ M γ c1 : ℝ) (hκ : 0 < κ) (hc1 : 2 * κ ≤ c1) (hb : -b ≤ x)
    (hloc : x ≤ κ * y + κ * M * Real.sqrt (hplus x) + γ) :
    x ≤ c1 * y + ((1 + |b| + (κ * M) ^ 2 + 2 * γ) -
      (c1 - 2 * κ) * ((-b - (1 + |b| + (κ * M) ^ 2 + 2 * γ)) / (2 * κ))) := by
  set g := 1 + |b| + (κ * M) ^ 2 + 2 * γ with hg
  have hh : hplus x ≤ x + 1 + |b| := by
    unfold hplus
    refine max_le ?_ ?_ <;> linarith [le_abs_self b, abs_nonneg b]
  have hs : Real.sqrt (hplus x) ^ 2 = hplus x :=
    Real.sq_sqrt (zero_le_one.trans (h5_one_le_hplus x))
  have ham := two_mul_le_add_sq (κ * M) (Real.sqrt (hplus x))
  have hx : x ≤ 2 * κ * y + g := by rw [hg]; linarith
  have hy : (-b - g) / (2 * κ) ≤ y := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hprod := mul_le_mul_of_nonneg_left hy (sub_nonneg.2 hc1)
  linarith

theorem lemma_2_4_ii_proof {X ι : Type*} [Fintype ι] (E : Set X) (U : ι → Set X)
    (hcover : ∀ Q ∉ E, ∃ j, Q ∈ U j) (hH hL : X → ℝ) (b : ℝ) (hb : ∀ Q, -b ≤ hH Q)
    (κ M γ : ι → ℝ) (hκ : ∀ j, 0 < κ j)
    (hloc : ∀ j, ∀ Q ∈ U j,
      hH Q ≤ κ j * hL Q + κ j * M j * Real.sqrt (hplus (hH Q)) + γ j) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ ∀ Q ∉ E, hH Q ≤ c1 * hL Q + c2 := by
  have hsum : 0 ≤ ∑ j, 2 * κ j :=
    Finset.sum_nonneg fun j _ => by linarith [hκ j]
  set c1 : ℝ := 1 + ∑ j, 2 * κ j with hc1
  have hc1j : ∀ j, 2 * κ j ≤ c1 := fun j => by
    have := Finset.single_le_sum (f := fun k => 2 * κ k) (fun k _ => by linarith [hκ k])
      (Finset.mem_univ j)
    rw [hc1]
    linarith
  let C : ι → ℝ := fun j => (1 + |b| + (κ j * M j) ^ 2 + 2 * γ j) -
    (c1 - 2 * κ j) * ((-b - (1 + |b| + (κ j * M j) ^ 2 + 2 * γ j)) / (2 * κ j))
  refine ⟨c1, ∑ j, |C j|, by linarith, fun Q hQ => ?_⟩
  obtain ⟨j, hj⟩ := hcover Q hQ
  have h1 : hH Q ≤ c1 * hL Q + C j :=
    h5_local_bound (hH Q) (hL Q) b (κ j) (M j) (γ j) c1 (hκ j) (hc1j j) (hb Q) (hloc j Q hj)
  have h2 : C j ≤ ∑ k, |C k| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ j))
  linarith

end KawaguchiSilverman
