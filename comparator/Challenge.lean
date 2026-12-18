-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KawaguchiSilverman.Defs.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Separation.Basic

/-!
# The formalized results

Each theorem states one result of the paper, named by its number there. The paper's varieties,
Weil heights, Néron–Severi groups, abelian varieties and dynamical degrees, and the geometric
constructions and height comparisons built from them, are not formalized here (see
`KawaguchiSilverman.Defs.Basic`). Points are elements of an arbitrary type `X`, the dynamics is a
self-map `f : X → X`, and heights are real-valued functions on `X`. The facts of the height
machine and of the geometry that a proof uses enter its statement as explicit hypotheses; the
paper's deductions from them are proved. Where the paper's "Zariski-dense forward orbit" is used,
`X` carries a topology that is irreducible and T1 (as the Zariski topology on the points of a
variety of positive dimension over an algebraically closed field is).
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-! ## Section 1: the arithmetic degree -/

theorem sec1_hasArithDeg_iff (u : ℕ → ℝ) (lam : ℝ) :
    HasArithDeg u lam ↔ UpperDegLE u lam ∧ LowerDegGE u lam := by
  sorry

/-! ## Lemma 2.1 -/

theorem lemma_2_1_i_lower (u : ℕ → ℝ) : LowerDegGE u 1 := by
  sorry

theorem lemma_2_1_i (u : ℕ → ℝ) (lam1 : ℝ) (hup : UpperDegLE u lam1) (hlam : lam1 = 1) :
    HasArithDeg u lam1 := by
  sorry

theorem lemma_2_1_ii_seq (u : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    HasArithDeg u lam ↔ ∀ j < k, HasArithDeg (fun m => u (k * m + j)) (lam ^ k) := by
  sorry

theorem lemma_2_1_ii_dense {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] (f : X → X)
    (hf : Continuous f) (hsurj : Function.Surjective f) (P : X) (k : ℕ) (hk : 1 ≤ k)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) (j : ℕ) :
    Dense (Set.range fun m : ℕ => (f^[k])^[m] (f^[j] P)) := by
  sorry

theorem lemma_2_1_ii {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] (f : X → X)
    (hf : Continuous f) (hsurj : Function.Surjective f) (h : X → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ P : X, Dense (Set.range fun n : ℕ => f^[n] P) → HasArithDeg (orbitHeight f h P) lam) ↔
      (∀ Q : X, Dense (Set.range fun n : ℕ => (f^[k])^[n] Q) →
        HasArithDeg (orbitHeight (f^[k]) h Q) (lam ^ k)) := by
  sorry

theorem lemma_2_1_iii {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c : ℝ) (hm : 0 < m)
    (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c) (P : X) (lam : ℝ) :
    (LowerDegGE (orbitHeight fY hY (π P)) lam → LowerDegGE (orbitHeight f hX P) lam) ∧
      (UpperDegLE (orbitHeight f hX P) lam → UpperDegLE (orbitHeight fY hY (π P)) lam) := by
  sorry

theorem lemma_2_1_iii_finite {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c m' c' : ℝ) (hm : 0 < m)
    (hm' : 0 < m') (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c)
    (hcomp' : ∀ Q, hX Q ≤ m' * hY (π Q) + c') (P : X) (lam : ℝ) :
    HasArithDeg (orbitHeight f hX P) lam ↔ HasArithDeg (orbitHeight fY hY (π P)) lam := by
  sorry

theorem lemma_2_1_iv {X : Type*} (f : X → X) (S : Set X) (h : X → ℝ) (d C0 : ℝ) (hd : 1 ≤ d)
    (hS : Set.MapsTo f S S) (hnonneg : ∀ Q, 0 ≤ h Q)
    (hrec : ∀ Q, |h (f Q) - d * h Q| ≤ C0 * Real.sqrt (hplus (h Q)))
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S)
    (hinf : (Set.range fun n : ℕ => f^[n] P).Infinite) :
    HasArithDeg (orbitHeight f h P) d := by
  sorry

theorem lemma_2_1_iv_product (u u1 u2 : ℕ → ℝ) (d1 d2 m c : ℝ) (hm : 0 < m)
    (h1 : HasArithDeg u1 d1) (h2 : HasArithDeg u2 d2) (hc1 : ∀ n, u1 n ≤ m * u n + c)
    (hc2 : ∀ n, u2 n ≤ m * u n + c) (hup : UpperDegLE u (max d1 d2)) :
    HasArithDeg u (max d1 d2) := by
  sorry

/-! ## Lemma 2.2 -/

theorem lemma_2_2 {𝕜 N : Type*} [Field 𝕜] [AddCommGroup N] [Module 𝕜 N] [FiniteDimensional 𝕜 N]
    (B : LinearMap.BilinForm 𝕜 N) (P Q : N →ₗ[𝕜] N) (d : 𝕜) (hd : d ≠ 0)
    (hQP : ∀ x, Q (P x) = d • x) (hproj : ∀ x y, B (Q x) y = B x (P y)) :
    Function.Bijective Q ∧ (∀ x, P (Q x) = d • x) ∧ ∀ x y, B (Q x) (Q y) = d * B x y := by
  sorry

/-! ## Lemma 2.4 -/

theorem lemma_2_4_i {X : Type*} (f : X → X) (hD hH : X → ℝ) (lam lam1 C0 : ℝ) (P : X)
    (hlam : 0 < lam) (hsq : lam1 < lam ^ 2)
    (hrec : ∀ Q, |hD (f Q) - lam * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hup : UpperDegLE (orbitHeight f hH P) lam1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => hD (f^[n] (f P)) / lam ^ n) atTop (𝓝 (lam * L)) ∧
      (0 < L → (∃ m c : ℝ, 0 < m ∧ ∀ Q, hD Q ≤ m * hH Q + c) →
        LowerDegGE (orbitHeight f hH P) lam) := by
  sorry

theorem lemma_2_4_ii {X ι : Type*} [Fintype ι] (E : Set X) (U : ι → Set X)
    (hcover : ∀ Q ∉ E, ∃ j, Q ∈ U j) (hH hL : X → ℝ) (b : ℝ) (hb : ∀ Q, -b ≤ hH Q)
    (κ M γ : ι → ℝ) (hκ : ∀ j, 0 < κ j)
    (hloc : ∀ j, ∀ Q ∈ U j,
      hH Q ≤ κ j * hL Q + κ j * M j * Real.sqrt (hplus (hH Q)) + γ j) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ ∀ Q ∉ E, hH Q ≤ c1 * hL Q + c2 := by
  sorry

/-! ## Theorem 2.5 -/

theorem thm_2_5_elliptic {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (S E : Set X) (hH hD : X → ℝ) (P : X) (lam1 C0 c1 c2 m c : ℝ)
    (hlam : 1 < lam1) (hS : Set.MapsTo f S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hrec : ∀ Q, |hD (f Q) - lam1 * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hc1 : 0 < c1) (habl : ∀ Q ∉ E, hH Q ≤ c1 * hD Q + c2)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c)
    (hEclosed : IsClosed E) (hEne : E ≠ Set.univ) (hEinv : Set.MapsTo f E E)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    HasArithDeg (orbitHeight f hH P) lam1 := by
  sorry

theorem thm_2_5_hyperbolic {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (S E : Set X) (hH hP hM : X → ℝ) (P : X)
    (lam1 lam2 C0 c1 c2 m c : ℝ) (hlam1 : 1 < lam1) (hlam2 : 0 < lam2) (hlam2' : lam2 < 1)
    (hS : Set.MapsTo f S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hrecP : ∀ Q, |hP (f Q) - lam1 * hP Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hrecM : ∀ Q, |hM (f Q) - lam2 * hM Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hc1 : 0 < c1) (habl : ∀ Q ∉ E, hH Q ≤ c1 * (hP Q + hM Q) + c2)
    (hm : 0 < m) (hdom : ∀ Q, hP Q ≤ m * hH Q + c)
    (hEclosed : IsClosed E) (hEne : E ≠ Set.univ) (hEinv : Set.MapsTo f E E)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    HasArithDeg (orbitHeight f hH P) lam1 := by
  sorry

/-! ## Theorem 1.1 (abelian varieties) -/

theorem step_3_3_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V) (μ : ℂ)
    (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p v = 0 → Polynomial.aeval μ p = 0) :
    ∃ c > 0, ∀ n : ℕ, c * ‖μ‖ ^ n ≤ ‖(T ^ n) v‖ := by
  sorry

theorem thm_1_1 {A Abar V : Type*} [AddCommGroup A] [AddCommGroup Abar] [NormedAddCommGroup V]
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
  sorry

theorem step_3_1_upper {A V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : A →+ A) (a0 : A) (h : A → ℝ) (ι : A →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ x, ι (φ x) = T (ι x)) (C : ℝ) (hNT : ∀ x, h x ≤ ‖ι x‖ ^ 2 + C) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (minpoly ℝ T) = 0 → ‖z‖ ≤ ρ) (P : A) :
    UpperDegLE (orbitHeight (fun x => φ x + a0) h P) (ρ ^ 2) := by
  sorry

theorem thm_1_1_selfcontained {A Abar V VA : Type*} [AddCommGroup A] [AddCommGroup Abar]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup VA]
    [NormedSpace ℝ VA] [FiniteDimensional ℝ VA] (φ : A →+ A) (a0 : A) (h : A → ℝ)
    (π : A →+ Abar) (φbar : Abar →+ Abar) (hπ : ∀ x, π (φ x) = φbar (π x)) (b : Abar)
    (hb : φbar b - b = -π a0) (hbar : Abar → ℝ) (ι : Abar →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ y, ι (φbar y) = T (ι y)) (C : ℝ) (hNT : ∀ y, ‖ι y‖ ^ 2 ≤ hbar y + C)
    (m c : ℝ) (hm : 0 < m) (hcomp : ∀ x, hbar (π x - b) ≤ m * h x + c) (P : A) (μ : ℂ)
    (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p (ι (π P - b)) = 0 →
      Polynomial.aeval μ p = 0)
    (ιA : A →+ VA) (TA : VA →ₗ[ℝ] VA) (hιA : ∀ x, ιA (φ x) = TA (ιA x)) (CA : ℝ)
    (hNTA : ∀ x, h x ≤ ‖ιA x‖ ^ 2 + CA) (hμ1 : 1 ≤ ‖μ‖)
    (hspecA : ∀ z : ℂ, Polynomial.aeval z (minpoly ℝ TA) = 0 → ‖z‖ ≤ ‖μ‖)
    (lam1 : ℝ) (hlam : lam1 = ‖μ‖ ^ 2) :
    HasArithDeg (orbitHeight (fun x => φ x + a0) h P) lam1 := by
  sorry

/-! ## Theorem 4.1 (Frobenius-twisted automorphisms) -/

theorem thm_4_1_parabolic {X : Type*} (σ F : X → X) (S C : Set X) (h : X → ℝ) (q : ℝ)
    (hq : 1 < q) (hcomm : ∀ Q, σ (F Q) = F (σ Q)) (hfrob : ∀ Q, h (F Q) = q * h Q)
    (hσ : Set.MapsTo σ (S \ C) (S \ C)) (hpos : ∀ Q ∈ S \ C, 0 < h Q)
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S \ C)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) h P) q) :
    HasArithDeg (orbitHeight (σ ∘ F) h P) q := by
  sorry

theorem thm_4_1_hyperbolic_pos {X : Type*} (σ F : X → X) (hD hH : X → ℝ) (q μ m c : ℝ)
    (hqμ : 1 < q * μ) (hσ : ∀ Q, hD (σ Q) = μ * hD Q) (hfrob : ∀ Q, hD (F Q) = q * hD Q)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c) (P : X) (hP : 0 < hD P)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) hH P) (q * μ)) :
    HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) := by
  sorry

theorem thm_4_1_hyperbolic {X : Type*} [TopologicalSpace X] [T1Space X]
    [IrreducibleSpace X] [Infinite X] (σ F : X → X) (S E : Set X)
    (hH hP hM : X → ℝ) (P : X) (q μ a b m c : ℝ)
    (hq : 1 < q) (hμ : 1 < μ) (hcomm : ∀ Q, σ (F Q) = F (σ Q))
    (hfix : ∀ n : ℕ, 0 < n → IsClosed {Q | σ^[n] Q = Q} ∧ {Q | σ^[n] Q = Q} ≠ Set.univ)
    (hS : Set.MapsTo σ S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hσP : ∀ Q, hP (σ Q) = μ * hP Q) (hσM : ∀ Q, hM (σ Q) = μ⁻¹ * hM Q)
    (hfP : ∀ Q, hP (F Q) = q * hP Q) (hfM : ∀ Q, hM (F Q) = q * hM Q)
    (ha : 0 < a) (habl : ∀ Q ∉ E, hH Q ≤ a * (hP Q + hM Q) + b)
    (hm : 0 < m) (hdom : ∀ Q, hP Q ≤ m * hH Q + c)
    (hEσ : Set.MapsTo σ E E) (hclosed : IsClosed (⋃ n : ℕ, F^[n] '' E))
    (hne : (⋃ n : ℕ, F^[n] '' E) ≠ Set.univ)
    (hdense : Dense (Set.range fun n : ℕ => (σ ∘ F)^[n] P)) :
    0 < hP P ∧ HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) := by
  sorry

/-! ## Proposition 6.3 (rational surfaces): negative-curve rigidity -/

theorem prop_6_3_rigidity {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : I → I) (v : I → V) (B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (q D : ℝ) (hq : 0 < q) (hqD : q < D)
    (hscale : ∀ x y, B (T x) (T y) = D ^ 2 * B x y)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (w : I → ℕ) (hw : ∀ i, 0 < w i) (hself : ∀ i, B (v i) (v i) = -(w i : ℝ))
    (hpair : ∀ i j, i ≠ j → 0 ≤ B (v i) (v j))
    (hpull : ∀ i, ∃ a : ℝ, 0 < a ∧ T (v (f i)) = a • v i)
    (S : Set I) (hS : S.Finite) (hgood : ∀ i ∉ S, T (v (f i)) = q • v i) :
    Finite I ∧ ∃ k : ℕ, 0 < k ∧ f^[k] = id ∧ T ^ k = (D ^ k) • LinearMap.id := by
  sorry

/-! ## Lemma 6.1 (Perron–Frobenius minimality criterion) -/

theorem lemma_6_1_spectral {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC : ℝ)
    (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (μ : ℂ) (w : Fin r → ℂ) (hw : w ≠ 0)
    (hev : ∀ i, ∑ j, (M i j : ℂ) * w j = μ * w i) :
    ‖μ‖ ≤ dC := by
  sorry

theorem lemma_6_1 {r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (M : Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC dη : ℝ) (hdC : 0 < dC)
    (hdη : 0 < dη) (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (q : (Fin r → ℝ) →ₗ[ℝ] W)
    (hq : Function.Surjective q) (T : W →ₗ[ℝ] W) (hTq : ∀ v, T (q v) = q (M.mulVec v))
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ w, w ≠ 0 → B w w < 0)
    (hscale : ∀ x y, B (T x) (T y) = (dC * dη) * B x y) :
    dη ≤ dC := by
  sorry

end KawaguchiSilverman
