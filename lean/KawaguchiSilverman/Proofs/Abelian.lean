-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Abelian varieties: the lower bound and the arithmetic degree

This file proves two results about orbits on abelian varieties.

* `step_3_3_lower_proof`: let `T` be a linear operator on a finite-dimensional real normed space,
  `v` a vector, and `μ` a complex number that is a root of every real polynomial `p` with
  `p(T) v = 0`. Then `‖T^n v‖ ≥ c |μ|^n` for some `c > 0` and all `n`. The proof does not use a
  Vandermonde argument. The map `p ↦ p(μ)` vanishes wherever `p ↦ p(T) v` does, so it factors
  through a real-linear functional `ℓ` on the space. That functional is continuous, so
  `|μ|^n = |ℓ(T^n v)| ≤ K ‖T^n v‖`.
* `thm_1_1_proof`: for `f(x) = φ(x) + a₀`, the orbit of `P` maps to the orbit of the vector
  `ι(π(P) - b̄)` under `T`. With the lower bound above and the height comparisons, the orbit
  heights are at least a positive constant times `|μ|^{2n}` minus a constant. Together with the
  assumed upper bound, the arithmetic degree exists and equals `|μ|²`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## Step 3.3: the lower bound -/

/-- If `p(μ) = 0` whenever `p(T) v = 0`, then `p ↦ p(μ)` factors as `p ↦ ℓ(p(T) v)` for a
real-linear functional `ℓ`. -/
theorem h6_exists_factor {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (v : V)
    (μ : ℂ) (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p v = 0 → Polynomial.aeval μ p = 0) :
    ∃ ℓ : V →ₗ[ℝ] ℂ, ∀ p : Polynomial ℝ, ℓ (Polynomial.aeval T p v) = Polynomial.aeval μ p := by
  let Φ : Polynomial ℝ →ₗ[ℝ] V := LinearMap.applyₗ v ∘ₗ (Polynomial.aeval T).toLinearMap
  let ψ : Polynomial ℝ →ₗ[ℝ] ℂ := (Polynomial.aeval μ).toLinearMap
  have hker : LinearMap.ker Φ ≤ LinearMap.ker ψ := fun p hp => hμ p hp
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend
    ((LinearMap.ker Φ).liftQ ψ hker ∘ₗ Φ.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ℓ, fun p => ?_⟩
  have h := LinearMap.congr_fun hℓ ⟨Φ p, LinearMap.mem_range_self Φ p⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
    Submodule.liftQ_apply] at h
  exact h

theorem step_3_3_lower_proof {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V) (μ : ℂ)
    (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p v = 0 → Polynomial.aeval μ p = 0) :
    ∃ c > 0, ∀ n : ℕ, c * ‖μ‖ ^ n ≤ ‖(T ^ n) v‖ := by
  obtain ⟨ℓ, hℓ⟩ := h6_exists_factor T v μ hμ
  obtain ⟨K, hKpos, hK⟩ := (LinearMap.toContinuousLinearMap ℓ).bound
  refine ⟨K⁻¹, inv_pos.2 hKpos, fun n => ?_⟩
  have h1 : ℓ ((T ^ n) v) = μ ^ n := by
    simpa using hℓ (Polynomial.X ^ n)
  have h2 : ‖μ‖ ^ n ≤ K * ‖(T ^ n) v‖ := by
    rw [← norm_pow, ← h1]
    exact hK _
  rw [inv_mul_le_iff₀ hKpos]
  exact h2

/-! ## Degree bounds for height sequences -/

/-- `(u⁺_n)^{1/n} ≥ 1`, since `u⁺_n ≥ 1`. -/
theorem h6_one_le_rootSeq (u : ℕ → ℝ) (n : ℕ) : 1 ≤ rootSeq u n :=
  Real.one_le_rpow (le_max_left _ _) (by positivity)

/-- The two one-sided degree bounds give the arithmetic degree. -/
theorem h6_hasArithDeg_of (u : ℕ → ℝ) (lam : ℝ) (hup : UpperDegLE u lam)
    (hlo : LowerDegGE u lam) : HasArithDeg u lam := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hlo ((lam - a) / 2) (by linarith)] with n hn
    linarith
  · filter_upwards [hup ((a - lam) / 2) (by linarith)] with n hn
    linarith

/-- If `u_n ≥ K λ^n - D` with `K > 0`, then the lower arithmetic degree is at least `λ`. -/
theorem h6_lowerDegGE_of_geom (u : ℕ → ℝ) (lam K D : ℝ) (hK : 0 < K)
    (hu : ∀ n, K * lam ^ n - D ≤ u n) : LowerDegGE u lam := by
  intro ε hε
  by_cases hle : lam - ε ≤ 1
  · exact Eventually.of_forall fun n => hle.trans (h6_one_le_rootSeq u n)
  rw [not_le] at hle
  have hlam : 0 < lam := by linarith
  have hr0 : 0 ≤ (lam - ε) / lam := div_nonneg (by linarith) hlam.le
  have hr1 : (lam - ε) / lam < 1 := by
    rw [div_lt_one hlam]
    linarith
  have hi1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ht : Tendsto (fun n : ℕ => ((lam - ε) / lam) ^ n + D * lam⁻¹ ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hlam.le) hi1).const_mul D)
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hK), eventually_ge_atTop 1] with n hn hn1
  have hpow : 0 < lam ^ n := pow_pos hlam n
  have hkey : (lam - ε) ^ n ≤ u n := by
    have hmul := mul_lt_mul_of_pos_right hn hpow
    rw [add_mul, div_pow, div_mul_cancel₀ _ hpow.ne', mul_assoc, inv_pow,
      inv_mul_cancel₀ hpow.ne', mul_one] at hmul
    linarith [hu n]
  calc lam - ε = ((lam - ε) ^ n) ^ ((n : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by linarith) (by omega)).symm
    _ ≤ hplus (u n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (hkey.trans (le_max_right _ _)) (by positivity)
    _ = rootSeq u n := rfl

/-! ## Theorem 1.1 -/

/-- Step 3.2: `x ↦ π(x) - b̄` carries the orbit of `f(x) = φ(x) + a₀` to the orbit of `φ̄`. -/
theorem h6_orbit_eq {A Abar : Type*} [AddCommGroup A] [AddCommGroup Abar] (φ : A →+ A)
    (a0 : A) (π : A →+ Abar) (φbar : Abar →+ Abar) (hπ : ∀ x, π (φ x) = φbar (π x)) (b : Abar)
    (hb : φbar b - b = -π a0) (P : A) (n : ℕ) :
    π ((fun x => φ x + a0)^[n] P) - b = φbar^[n] (π P - b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hb' : φbar b = b - π a0 := by
      rw [sub_eq_add_neg, ← hb]
      abel
    simp only [map_add, map_sub, hπ, hb']
    abel

/-- `ι` carries the orbit of `φ̄` to the orbit of `T`. -/
theorem h6_iota_iter {Abar V : Type*} [AddCommGroup Abar] [AddCommGroup V] [Module ℝ V]
    (φbar : Abar →+ Abar) (ι : Abar →+ V) (T : V →ₗ[ℝ] V) (hι : ∀ y, ι (φbar y) = T (ι y))
    (y : Abar) (n : ℕ) : ι (φbar^[n] y) = (T ^ n) (ι y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', hι, ih, pow_succ', Module.End.mul_apply]

theorem thm_1_1_proof {A Abar V : Type*} [AddCommGroup A] [AddCommGroup Abar]
    [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (φ : A →+ A) (a0 : A) (h : A → ℝ)
    (π : A →+ Abar) (φbar : Abar →+ Abar) (hπ : ∀ x, π (φ x) = φbar (π x)) (b : Abar)
    (hb : φbar b - b = -π a0) (hbar : Abar → ℝ) (ι : Abar →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ y, ι (φbar y) = T (ι y)) (C : ℝ) (hNT : ∀ y, ‖ι y‖ ^ 2 ≤ hbar y + C)
    (m c : ℝ) (hm : 0 < m) (hcomp : ∀ x, hbar (π x - b) ≤ m * h x + c) (P : A) (μ : ℂ)
    (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p (ι (π P - b)) = 0 →
      Polynomial.aeval μ p = 0)
    (lam1 : ℝ) (hlam : lam1 = ‖μ‖ ^ 2)
    (hup : UpperDegLE (orbitHeight (fun x => φ x + a0) h P) lam1) :
    HasArithDeg (orbitHeight (fun x => φ x + a0) h P) lam1 := by
  obtain ⟨c0, hc0, hlow⟩ := step_3_3_lower_proof T (ι (π P - b)) μ hμ
  refine h6_hasArithDeg_of _ _ hup ?_
  subst hlam
  refine h6_lowerDegGE_of_geom _ (‖μ‖ ^ 2) (c0 ^ 2 / m) ((c + C) / m)
    (div_pos (pow_pos hc0 2) hm) fun n => ?_
  have horb : ι (π ((fun x => φ x + a0)^[n] P) - b) = (T ^ n) (ι (π P - b)) := by
    rw [h6_orbit_eq φ a0 π φbar hπ b hb P n, h6_iota_iter φbar ι T hι]
  have hNTn := hNT (π ((fun x => φ x + a0)^[n] P) - b)
  rw [horb] at hNTn
  have hcompn := hcomp ((fun x => φ x + a0)^[n] P)
  have hsq : (c0 * ‖μ‖ ^ n) ^ 2 ≤ ‖(T ^ n) (ι (π P - b))‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hlow n) 2
  have hexp : (c0 * ‖μ‖ ^ n) ^ 2 = c0 ^ 2 * (‖μ‖ ^ 2) ^ n := by ring
  show c0 ^ 2 / m * (‖μ‖ ^ 2) ^ n - (c + C) / m ≤ h ((fun x => φ x + a0)^[n] P)
  rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hm]
  linarith

end KawaguchiSilverman
