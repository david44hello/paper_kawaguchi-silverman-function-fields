-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Tower

/-!
# The self-contained upper bound for the arithmetic degree

Let `f(x) = φ(x) + a₀` on an abelian group `A`, and let `ι : A → V` be an additive map into a
finite-dimensional real normed space that turns `φ` into a linear map `T`. If every complex root of
the minimal polynomial of `T` has modulus at most `ρ ≥ 1`, and the height satisfies
`h ≤ ‖ι(·)‖² + C`, then the upper arithmetic degree of every orbit is at most `ρ²`.

The proof has three steps.

* Growth of `T ^ n`: for every `r > ρ` there is `K` with `‖T ^ n w‖ ≤ K r ^ n ‖w‖`. We write `T` as
  a real matrix, view it as a complex matrix, and apply Gelfand's formula: every point of the
  spectrum is a root of the minimal polynomial, so the spectral radius is at most `ρ`.
* The orbit: `ι(f^n(P)) = T^n ι(P) + ∑_{m<n} T^m ι(a₀)`, so `‖ι(f^n(P))‖ ≤ B r ^ n` (as `r > 1`).
* The heights: `max(1, h(f^n(P))) ≤ D (r²)^n`, and `r²` can be taken as close to `ρ²` as we like.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Every point of the spectrum of a real matrix, viewed as a complex matrix, is a root of every
real polynomial that kills the matrix. -/
theorem h7_spectrum_root {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (p : Polynomial ℝ)
    (hp : Polynomial.aeval M p = 0) (z : ℂ)
    (hz : z ∈ spectrum ℂ ((Algebra.ofId ℝ ℂ).mapMatrix M)) : Polynomial.aeval z p = 0 := by
  rcases subsingleton_or_nontrivial (Matrix (Fin d) (Fin d) ℂ) with hs | hs
  · simp [spectrum.of_subsingleton] at hz
  have h1 := spectrum.subset_polynomial_aeval ((Algebra.ofId ℝ ℂ).mapMatrix M)
    (p.map (algebraMap ℝ ℂ)) ⟨z, hz, rfl⟩
  have h2 : Polynomial.aeval ((Algebra.ofId ℝ ℂ).mapMatrix M) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hp, map_zero]
  rw [h2, spectrum.zero_eq, Set.mem_singleton_iff] at h1
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact h1

/-- The spectral radius of the complexified matrix is at most the bound `ρ` on the complex roots
of a real polynomial that kills the matrix. -/
theorem h7_spectralRadius_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (p : Polynomial ℝ)
    (hp : Polynomial.aeval M p = 0) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ ρ) :
    spectralRadius ℂ ((Algebra.ofId ℝ ℂ).mapMatrix M) ≤ ENNReal.ofReal ρ := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  rw [ENNReal.ofReal, ENNReal.coe_le_coe, Real.le_toNNReal_iff_coe_le hρ, coe_nnnorm]
  exact hspec z (h7_spectrum_root M p hp z hz)

/-- Viewing a real matrix as a complex matrix does not change its `L∞` operator norm. -/
theorem h7_norm_mapMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖(Algebra.ofId ℝ ℂ).mapMatrix A‖ = ‖A‖ := by
  simp only [Matrix.linfty_opNorm_def, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Algebra.ofId_apply, Complex.coe_algebraMap, Complex.nnnorm_real]

/-- Gelfand's formula, made quantitative: the powers of a real matrix killed by a real polynomial
whose complex roots all have modulus at most `ρ` grow at most like `r ^ n`, for any `r > ρ`. -/
theorem h7_matrix_pow_bound {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (p : Polynomial ℝ)
    (hp : Polynomial.aeval M p = 0) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z p = 0 → ‖z‖ ≤ ρ) (r : ℝ) (hr : ρ < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖M ^ n‖ ≤ K * r ^ n := by
  set Mc := (Algebra.ofId ℝ ℂ).mapMatrix M
  have hr0 : 0 < r := hρ.trans_lt hr
  have hlim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Mc
  have hlt : spectralRadius ℂ Mc < ENNReal.ofReal r :=
    (h7_spectralRadius_le M p hp ρ hρ hspec).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr0).2 hr)
  have hev : ∀ᶠ n : ℕ in atTop, ‖M ^ n‖ ≤ r ^ n := by
    filter_upwards [hlim.eventually_lt_const hlt, eventually_ne_atTop 0] with n hn hn0
    rw [ENNReal.ofReal_lt_ofReal_iff hr0, one_div] at hn
    rw [← h7_norm_mapMatrix, map_pow, ← Real.rpow_inv_natCast_pow (norm_nonneg (Mc ^ n)) hn0]
    exact pow_le_pow_left₀ (by positivity) hn.le n
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨1 + ∑ m ∈ Finset.range N, ‖M ^ m‖ / r ^ m, by positivity, fun n => ?_⟩
  have hrn : 0 < r ^ n := pow_pos hr0 n
  rcases lt_or_ge n N with hn | hn
  · have h1 : ‖M ^ n‖ / r ^ n ≤ ∑ m ∈ Finset.range N, ‖M ^ m‖ / r ^ m :=
      Finset.single_le_sum (f := fun m => ‖M ^ m‖ / r ^ m) (fun m _ => by positivity)
        (Finset.mem_range.2 hn)
    rw [div_le_iff₀ hrn] at h1
    nlinarith
  · have h2 : 0 ≤ ∑ m ∈ Finset.range N, ‖M ^ m‖ / r ^ m := by positivity
    nlinarith [hN n hn]

/-- The same bound for a linear operator on a finite-dimensional real normed space whose minimal
polynomial has all complex roots of modulus at most `ρ`: `‖T ^ n w‖ ≤ K r ^ n ‖w‖` for `r > ρ`. -/
theorem h7_linear_pow_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (minpoly ℝ T) = 0 → ‖z‖ ≤ ρ) (r : ℝ) (hr : ρ < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (w : V), ‖(T ^ n) w‖ ≤ K * r ^ n * ‖w‖ := by
  set b := Module.finBasis ℝ V
  set M := LinearMap.toMatrix b b T
  have hM : Polynomial.aeval M (minpoly ℝ T) = 0 := by
    rw [← LinearMap.minpoly_toMatrix b T]
    exact minpoly.aeval ℝ M
  obtain ⟨K, hK0, hK⟩ := h7_matrix_pow_bound M (minpoly ℝ T) hM ρ hρ hspec r hr
  set e := b.equivFun.toContinuousLinearEquiv
  set eL := e.toContinuousLinearMap
  set eS := e.symm.toContinuousLinearMap
  have hr0 : 0 ≤ r := hρ.trans hr.le
  refine ⟨‖eS‖ * K * ‖eL‖, by positivity, fun n w => ?_⟩
  have hrep : eL ((T ^ n) w) = (M ^ n).mulVec (eL w) := by
    simp only [eL, e, ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv',
      Module.Basis.equivFun_apply, M, LinearMap.toMatrix_pow, LinearMap.toMatrix_mulVec_repr]
  have hinv : eS (eL ((T ^ n) w)) = (T ^ n) w := by
    simp [eS, eL]
  calc ‖(T ^ n) w‖ = ‖eS (eL ((T ^ n) w))‖ := by rw [hinv]
    _ ≤ ‖eS‖ * ‖eL ((T ^ n) w)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖eS‖ * ‖(M ^ n).mulVec (eL w)‖ := by rw [hrep]
    _ ≤ ‖eS‖ * (‖M ^ n‖ * ‖eL w‖) := by
        gcongr
        exact Matrix.linfty_opNorm_mulVec _ _
    _ ≤ ‖eS‖ * ((K * r ^ n) * (‖eL‖ * ‖w‖)) := by
        gcongr
        · exact hK n
        · exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖eS‖ * K * ‖eL‖ * r ^ n * ‖w‖ := by ring

/-- The orbit of `P` under `f(x) = φ(x) + a₀`, seen through `ι`:
`ι(f^n(P)) = T^n ι(P) + ∑_{m<n} T^m ι(a₀)`. -/
theorem h7_orbit_formula {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℝ V]
    (φ : A →+ A) (a0 : A) (ι : A →+ V) (T : V →ₗ[ℝ] V) (hι : ∀ x, ι (φ x) = T (ι x)) (P : A)
    (n : ℕ) :
    ι ((fun x => φ x + a0)^[n] P) = (T ^ n) (ι P) + ∑ m ∈ Finset.range n, (T ^ m) (ι a0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', map_add, hι, ih, map_add, map_sum, Finset.sum_range_succ',
      pow_zero, Module.End.one_apply]
    simp only [pow_succ', Module.End.mul_apply]
    abel

/-- `∑_{m<n} r^m ≤ r^n / (r - 1)` for `r > 1`. -/
theorem h7_geom_sum_le (r : ℝ) (hr : 1 < r) (n : ℕ) :
    ∑ m ∈ Finset.range n, r ^ m ≤ r ^ n / (r - 1) := by
  rw [geom_sum_eq hr.ne']
  have hr1 : 0 < r - 1 := by linarith
  gcongr
  linarith

/-- Through `ι`, the orbit grows at most like `r ^ n`, once `‖T ^ n w‖ ≤ K r ^ n ‖w‖` and
`r > 1`. -/
theorem h7_orbit_norm_bound {A V : Type*} [AddCommGroup A] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (φ : A →+ A) (a0 : A) (ι : A →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ x, ι (φ x) = T (ι x)) (P : A) (K r : ℝ) (hK0 : 0 ≤ K) (hr : 1 < r)
    (hK : ∀ (n : ℕ) (w : V), ‖(T ^ n) w‖ ≤ K * r ^ n * ‖w‖) (n : ℕ) :
    ‖ι ((fun x => φ x + a0)^[n] P)‖ ≤ K * (‖ι P‖ + ‖ι a0‖ / (r - 1)) * r ^ n := by
  have hr1 : 0 < r - 1 := by linarith
  rw [h7_orbit_formula φ a0 ι T hι P n]
  calc ‖(T ^ n) (ι P) + ∑ m ∈ Finset.range n, (T ^ m) (ι a0)‖
      ≤ ‖(T ^ n) (ι P)‖ + ‖∑ m ∈ Finset.range n, (T ^ m) (ι a0)‖ := norm_add_le _ _
    _ ≤ K * r ^ n * ‖ι P‖ + ∑ m ∈ Finset.range n, K * r ^ m * ‖ι a0‖ :=
        add_le_add (hK n _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => hK m _))
    _ = K * r ^ n * ‖ι P‖ + K * ‖ι a0‖ * ∑ m ∈ Finset.range n, r ^ m := by
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ K * r ^ n * ‖ι P‖ + K * ‖ι a0‖ * (r ^ n / (r - 1)) := by
        gcongr
        exact h7_geom_sum_le r hr n
    _ = K * (‖ι P‖ + ‖ι a0‖ / (r - 1)) * r ^ n := by
        field_simp

/-- Section 3, Step 3.1 (the self-contained upper bound): `ᾱ_f(P) ≤ ρ²` for `f(x) = φ(x) + a₀`,
when `ι` intertwines `φ` with a linear `T` whose minimal polynomial has all complex roots of
modulus at most `ρ ≥ 1`, and `h ≤ ‖ι(·)‖² + C`. -/
theorem step_3_1_upper_proof {A V : Type*} [AddCommGroup A] [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : A →+ A) (a0 : A) (h : A → ℝ) (ι : A →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ x, ι (φ x) = T (ι x)) (C : ℝ) (hNT : ∀ x, h x ≤ ‖ι x‖ ^ 2 + C) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (minpoly ℝ T) = 0 → ‖z‖ ≤ ρ) (P : A) :
    UpperDegLE (orbitHeight (fun x => φ x + a0) h P) (ρ ^ 2) := by
  intro ε hε
  set s := ρ ^ 2 + ε / 2 with hs
  have hs1 : 1 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  set r := Real.sqrt s with hr_def
  have hrs : r ^ 2 = s := Real.sq_sqrt hs0.le
  have hρr : ρ < r := by
    rw [hr_def, Real.lt_sqrt (by linarith)]
    linarith
  have hr1 : 1 < r := hρ.trans_lt hρr
  obtain ⟨K, hK0, hK⟩ := h7_linear_pow_bound T ρ (by linarith) hspec r hρr
  set B := K * (‖ι P‖ + ‖ι a0‖ / (r - 1))
  set D := 1 + B ^ 2 + |C|
  set q := (ρ ^ 2 + ε) / s
  have hq : 1 < q := by
    rw [one_lt_div hs0]
    linarith
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop D,
    eventually_ne_atTop 0] with n hn hn0
  have hsn : 1 ≤ s ^ n := one_le_pow₀ hs1
  have hbound : ‖ι ((fun x => φ x + a0)^[n] P)‖ ≤ B * r ^ n :=
    h7_orbit_norm_bound φ a0 ι T hι P K r hK0 hr1 hK n
  have hh : orbitHeight (fun x => φ x + a0) h P n ≤ B ^ 2 * s ^ n + C := by
    have hsq : ‖ι ((fun x => φ x + a0)^[n] P)‖ ^ 2 ≤ (B * r ^ n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hBr : (B * r ^ n) ^ 2 = B ^ 2 * s ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, hrs]
    exact (hNT _).trans (by linarith)
  have hD : D * s ^ n ≤ (ρ ^ 2 + ε) ^ n :=
    calc D * s ^ n ≤ q ^ n * s ^ n := by gcongr
      _ = (ρ ^ 2 + ε) ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hs0.ne']
  have hplus_le : hplus (orbitHeight (fun x => φ x + a0) h P n) ≤ (ρ ^ 2 + ε) ^ n := by
    refine max_le ?_ (hh.trans ?_)
    · nlinarith [sq_nonneg B, abs_nonneg C]
    · nlinarith [sq_nonneg B, abs_nonneg C, le_abs_self C]
  have hplus_nonneg : 0 ≤ hplus (orbitHeight (fun x => φ x + a0) h P n) :=
    zero_le_one.trans (le_max_left _ _)
  calc rootSeq (orbitHeight (fun x => φ x + a0) h P) n
      = hplus (orbitHeight (fun x => φ x + a0) h P n) ^ ((n : ℝ)⁻¹) := rfl
    _ ≤ ((ρ ^ 2 + ε) ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hplus_nonneg hplus_le (by positivity)
    _ = ρ ^ 2 + ε := Real.pow_rpow_inv_natCast (by positivity) hn0

end KawaguchiSilverman
