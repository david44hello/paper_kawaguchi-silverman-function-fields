-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Linear algebra lemmas

This file proves three linear-algebra facts used by the paper.

* `lemma_2_2_proof`: if `Q ∘ P = d` with `d ≠ 0` on a finite-dimensional space and `Q` is the
  adjoint of `P` for a bilinear form `B`, then `Q` is bijective, `P ∘ Q = d`, and `Q` scales `B`
  by `d`.
* `lemma_6_1_spectral_proof`: if a nonnegative matrix `M` satisfies `M m ≤ d_C m` for a positive
  vector `m`, then every complex eigenvalue `μ` of `M` has `‖μ‖ ≤ d_C`.
* `lemma_6_1_proof`: if a map `T` on a nonzero space `W` carries a negative definite form `B` to
  `(d_C d_η) B` and acts through such a matrix `M` via a surjection `ℝ^r → W`, then `d_η ≤ d_C`.
  The proof compares the growth `(d_C d_η)^n` of `B (Tⁿ w) (Tⁿ w)` with the bound `d_C^(2n)`
  coming from `|Mⁿ v| ≤ K d_Cⁿ m`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## Lemma 2.2 -/

theorem lemma_2_2_proof {𝕜 N : Type*} [Field 𝕜] [AddCommGroup N] [Module 𝕜 N]
    [FiniteDimensional 𝕜 N]
    (B : LinearMap.BilinForm 𝕜 N) (P Q : N →ₗ[𝕜] N) (d : 𝕜) (hd : d ≠ 0)
    (hQP : ∀ x, Q (P x) = d • x) (hproj : ∀ x y, B (Q x) y = B x (P y)) :
    Function.Bijective Q ∧ (∀ x, P (Q x) = d • x) ∧ ∀ x y, B (Q x) (Q y) = d * B x y := by
  have hsurj : Function.Surjective Q := fun x =>
    ⟨P (d⁻¹ • x), by rw [hQP, smul_smul, mul_inv_cancel₀ hd, one_smul]⟩
  have hinj : Function.Injective Q := LinearMap.injective_iff_surjective.mpr hsurj
  have hPQ : ∀ x, P (Q x) = d • x := fun x => hinj (by rw [hQP, map_smul])
  refine ⟨⟨hinj, hsurj⟩, hPQ, fun x y => ?_⟩
  rw [hproj, hPQ, map_smul, smul_eq_mul]

/-! ## Lemma 6.1 -/

theorem lemma_6_1_spectral_proof {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC : ℝ)
    (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (μ : ℂ) (w : Fin r → ℂ) (hw : w ≠ 0)
    (hev : ∀ i, ∑ j, (M i j : ℂ) * w j = μ * w i) :
    ‖μ‖ ≤ dC := by
  obtain ⟨i1, hi1⟩ := Function.ne_iff.mp hw
  obtain ⟨i0, -, hi0⟩ :=
    Finset.univ.exists_max_image (fun i => ‖w i‖ / m i) ⟨i1, Finset.mem_univ _⟩
  set α := ‖w i0‖ / m i0 with hα_def
  have hαpos : 0 < α :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hi1) (hm i1)) (hi0 i1 (Finset.mem_univ _))
  have hbound : ∀ j, ‖w j‖ ≤ α * m j := fun j =>
    (div_le_iff₀ (hm j)).mp (hi0 j (Finset.mem_univ _))
  have hwα : ‖w i0‖ = α * m i0 := by rw [hα_def, div_mul_cancel₀ _ (hm i0).ne']
  have hw0 : 0 < ‖w i0‖ := by rw [hwα]; exact mul_pos hαpos (hm i0)
  have key : ‖μ‖ * ‖w i0‖ ≤ dC * ‖w i0‖ := by
    calc ‖μ‖ * ‖w i0‖ = ‖∑ j, (M i0 j : ℂ) * w j‖ := by rw [hev, norm_mul]
      _ ≤ ∑ j, ‖(M i0 j : ℂ) * w j‖ := norm_sum_le _ _
      _ = ∑ j, M i0 j * ‖w j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i0 j)]
      _ ≤ ∑ j, M i0 j * (α * m j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hM i0 j)
      _ = α * ∑ j, M i0 j * m j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ α * (dC * m i0) := mul_le_mul_of_nonneg_left (hMm i0) hαpos.le
      _ = dC * ‖w i0‖ := by rw [hwα]; ring
  exact le_of_mul_le_mul_right key hw0

/-- Iterating a nonnegative matrix `M` with `M m ≤ dC m` keeps a vector dominated by
`K dCⁿ m`. -/
theorem h4_iterate_bound {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (m : Fin r → ℝ) (dC : ℝ) (hdC : 0 ≤ dC) (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i)
    (v : Fin r → ℝ) (K : ℝ) (hK : 0 ≤ K) (hv : ∀ i, |v i| ≤ K * m i) (n : ℕ) :
    ∀ i, |((fun x => M.mulVec x)^[n] v) i| ≤ K * dC ^ n * m i := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    calc |(M.mulVec ((fun x => M.mulVec x)^[n] v)) i|
        = |∑ j, M i j * ((fun x => M.mulVec x)^[n] v) j| := rfl
      _ ≤ ∑ j, |M i j * ((fun x => M.mulVec x)^[n] v) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, M i j * |((fun x => M.mulVec x)^[n] v) j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hM i j)]
      _ ≤ ∑ j, M i j * (K * dC ^ n * m j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = K * dC ^ n * ∑ j, M i j * m j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ K * dC ^ n * (dC * m i) := mul_le_mul_of_nonneg_left (hMm i) (by positivity)
      _ = K * dC ^ (n + 1) * m i := by ring

/-- A bilinear form pulled back to `ℝ^r` along a linear map is bounded by `c² S` on the vectors
dominated by `c m`. -/
theorem h4_bilin_bound {r : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (q : (Fin r → ℝ) →ₗ[ℝ] W) (m : Fin r → ℝ) :
    ∃ S : ℝ, ∀ (c : ℝ) (u : Fin r → ℝ), (∀ i, |u i| ≤ c * m i) →
      |B (q u) (q u)| ≤ c ^ 2 * S := by
  set A := LinearMap.toMatrix₂' ℝ (B.compl₁₂ q q)
  refine ⟨∑ i, ∑ j, m i * m j * |A i j|, fun c u hu => ?_⟩
  have hexp : B (q u) (q u) = ∑ i, ∑ j, u i * (u j * A i j) := by
    have h := congrArg (fun F => F u u) (Matrix.toLinearMap₂'_toMatrix' (R := ℝ) (B.compl₁₂ q q))
    simp only [Matrix.toLinearMap₂'_apply, LinearMap.compl₁₂_apply, smul_eq_mul] at h
    exact h.symm
  rw [hexp]
  calc |∑ i, ∑ j, u i * (u j * A i j)|
      ≤ ∑ i, |∑ j, u i * (u j * A i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |u i * (u j * A i j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (c * m i) * ((c * m j) * |A i j|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hu i)
          (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) (hu i))
    _ = c ^ 2 * ∑ i, ∑ j, m i * m j * |A i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem lemma_6_1_proof {r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (M : Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC dη : ℝ) (hdC : 0 < dC)
    (hdη : 0 < dη) (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (q : (Fin r → ℝ) →ₗ[ℝ] W)
    (hq : Function.Surjective q) (T : W →ₗ[ℝ] W) (hTq : ∀ v, T (q v) = q (M.mulVec v))
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ w, w ≠ 0 → B w w < 0)
    (hscale : ∀ x y, B (T x) (T y) = (dC * dη) * B x y) :
    dη ≤ dC := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨v, rfl⟩ := hq w
  have hTu : ∀ n : ℕ, T^[n] (q v) = q ((fun x => M.mulVec x)^[n] v) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hTq]
  have hBn : ∀ n : ℕ, B (T^[n] (q v)) (T^[n] (q v)) = (dC * dη) ^ n * B (q v) (q v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', hscale, ih, pow_succ]; ring
  set K := ∑ i, |v i| / m i with hK_def
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hm i).le
  have hvK : ∀ i, |v i| ≤ K * m i := fun i => by
    rw [← div_le_iff₀ (hm i)]
    exact Finset.single_le_sum (f := fun i => |v i| / m i)
      (fun j _ => div_nonneg (abs_nonneg _) (hm j).le) (Finset.mem_univ i)
  obtain ⟨S, hS⟩ := h4_bilin_bound B q m
  set c := -B (q v) (q v) with hc_def
  have hc : 0 < c := neg_pos.mpr (hB _ hw)
  have hineq : ∀ n : ℕ, c * (dη / dC) ^ n ≤ K ^ 2 * S := by
    intro n
    have h1 := hS (K * dC ^ n) _ (h4_iterate_bound M hM m dC hdC.le hMm v K hK0 hvK n)
    rw [← hTu, hBn] at h1
    have hpos : 0 < (dC ^ 2) ^ n := by positivity
    have e1 : |(dC * dη) ^ n * B (q v) (q v)| = (dC ^ 2) ^ n * (c * (dη / dC) ^ n) := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_neg (hB _ hw), ← hc_def, div_pow,
        mul_pow, pow_two, mul_pow]
      field_simp
    have e2 : (K * dC ^ n) ^ 2 * S = (dC ^ 2) ^ n * (K ^ 2 * S) := by ring
    rw [e1, e2] at h1
    exact le_of_mul_le_mul_left h1 hpos
  refine le_of_not_gt fun hlt => ?_
  have hρ : 1 < dη / dC := (one_lt_div hdC).mpr hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K ^ 2 * S / c) hρ
  have := hineq n
  rw [div_lt_iff₀ hc] at hn
  linarith [mul_comm c ((dη / dC) ^ n)]

end KawaguchiSilverman
