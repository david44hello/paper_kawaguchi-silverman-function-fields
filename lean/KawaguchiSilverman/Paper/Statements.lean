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
public import KawaguchiSilverman.Proofs.Abelian
public import KawaguchiSilverman.Proofs.Basic
public import KawaguchiSilverman.Proofs.Curves
public import KawaguchiSilverman.Proofs.Iterate
public import KawaguchiSilverman.Proofs.LinearAlgebra
public import KawaguchiSilverman.Proofs.CanonicalHeight
public import KawaguchiSilverman.Proofs.Trichotomy
public import KawaguchiSilverman.Proofs.Twist
public import KawaguchiSilverman.Proofs.UpperBound
public import KawaguchiSilverman.Proofs.NegativeCurves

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

/-- Section 1: the arithmetic degree `α = lim (u⁺_n)^{1/n}` exists and equals `λ` exactly when the
upper arithmetic degree is at most `λ` and the lower arithmetic degree is at least `λ`. -/
theorem sec1_hasArithDeg_iff (u : ℕ → ℝ) (lam : ℝ) :
    HasArithDeg u lam ↔ UpperDegLE u lam ∧ LowerDegGE u lam :=
  sec1_hasArithDeg_iff_proof u lam

/-! ## Lemma 2.1 -/

/-- Lemma 2.1(1), lower bound: `α̲ ≥ 1`, since `h⁺ ≥ 1`. -/
theorem lemma_2_1_i_lower (u : ℕ → ℝ) : LowerDegGE u 1 :=
  lemma_2_1_i_lower_proof u

/-- Lemma 2.1(1), the case `λ₁ = 1`: given the upper bound `ᾱ ≤ λ₁` (cited in the paper from
[Matsuzawa 2020, Theorem 1.4] and [Xie 2023, Proposition 2.10]), if `λ₁ = 1` then the arithmetic
degree exists and equals `λ₁`. -/
theorem lemma_2_1_i (u : ℕ → ℝ) (lam1 : ℝ) (hup : UpperDegLE u lam1) (hlam : lam1 = 1) :
    HasArithDeg u lam1 :=
  lemma_2_1_i_proof u lam1 hup hlam

/-- Lemma 2.1(2), the step on height sequences: for `k ≥ 1` and `λ > 0`, `(u⁺_n)^{1/n} → λ` if and
only if, for every residue `j < k`, the subsequence along `n = k m + j` satisfies
`(u⁺_{km+j})^{1/m} → λ^k`. -/
theorem lemma_2_1_ii_seq (u : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    HasArithDeg u lam ↔ ∀ j < k, HasArithDeg (fun m => u (k * m + j)) (lam ^ k) :=
  lemma_2_1_ii_seq_proof u k hk lam hlam

/-- Lemma 2.1(2), the density step: on an irreducible space, if `f` is continuous and surjective
and the forward `f`-orbit of `P` is dense, then for `k ≥ 1` every forward `f^k`-orbit of
`f^j(P)` is dense. -/
theorem lemma_2_1_ii_dense {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] (f : X → X)
    (hf : Continuous f) (hsurj : Function.Surjective f) (P : X) (k : ℕ) (hk : 1 ≤ k)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) (j : ℕ) :
    Dense (Set.range fun m : ℕ => (f^[k])^[m] (f^[j] P)) :=
  lemma_2_1_ii_dense_proof f hf hsurj P k hk hdense j

/-- Lemma 2.1(2) (iterate invariance): on an irreducible space, with `f` continuous and
surjective, `k ≥ 1` and `λ > 0`, the conjecture `α_f(P) = λ` for all points with dense `f`-orbit
holds if and only if `α_{f^k}(Q) = λ^k` for all points with dense `f^k`-orbit. -/
theorem lemma_2_1_ii {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] (f : X → X)
    (hf : Continuous f) (hsurj : Function.Surjective f) (h : X → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ P : X, Dense (Set.range fun n : ℕ => f^[n] P) → HasArithDeg (orbitHeight f h P) lam) ↔
      (∀ Q : X, Dense (Set.range fun n : ℕ => (f^[k])^[n] Q) →
        HasArithDeg (orbitHeight (f^[k]) h Q) (lam ^ k)) :=
  lemma_2_1_ii_proof f hf hsurj h k hk lam hlam

/-- Lemma 2.1(3) (equivariant morphisms): if `π ∘ f = f_Y ∘ π` and
`h_Y(π(Q)) ≤ m h_X(Q) + c` with `m > 0` (functoriality of heights and `m H_X - π^* H_Y` ample),
then the lower and upper arithmetic degrees of `f` at `P` are at least those of `f_Y` at `π(P)`. -/
theorem lemma_2_1_iii {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c : ℝ) (hm : 0 < m)
    (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c) (P : X) (lam : ℝ) :
    (LowerDegGE (orbitHeight fY hY (π P)) lam → LowerDegGE (orbitHeight f hX P) lam) ∧
      (UpperDegLE (orbitHeight f hX P) lam → UpperDegLE (orbitHeight fY hY (π P)) lam) :=
  lemma_2_1_iii_proof f fY π hequiv hX hY m c hm hcomp P lam

/-- Lemma 2.1(3), finite `π`: when the heights are comparable in both directions (as for finite
`π`, where `π^* H_Y` is ample), the arithmetic degree of `f` at `P` exists and equals `λ` exactly
when that of `f_Y` at `π(P)` does. -/
theorem lemma_2_1_iii_finite {X Y : Type*} (f : X → X) (fY : Y → Y) (π : X → Y)
    (hequiv : ∀ Q, π (f Q) = fY (π Q)) (hX : X → ℝ) (hY : Y → ℝ) (m c m' c' : ℝ) (hm : 0 < m)
    (hm' : 0 < m') (hcomp : ∀ Q, hY (π Q) ≤ m * hX Q + c)
    (hcomp' : ∀ Q, hX Q ≤ m' * hY (π Q) + c') (P : X) (lam : ℝ) :
    HasArithDeg (orbitHeight f hX P) lam ↔ HasArithDeg (orbitHeight fY hY (π P)) lam :=
  lemma_2_1_iii_finite_proof f fY π hequiv hX hY m c m' c' hm hm' hcomp hcomp' P lam

/-- Lemma 2.1(4) (curves): let `f` map `S` (the points over a finite extension `K'`) to itself,
let `h ≥ 0` satisfy Northcott's finiteness on `S` and the bound
`|h(f(Q)) - d h(Q)| ≤ C₀ √(h⁺(Q))` (from `f_C^* H_C - d H_C ∈ Pic⁰(C)` and the algebraic
equivalence bound), with `d ≥ 1`. If the forward orbit of `P ∈ S` is infinite, then the
arithmetic degree exists and equals `d`. -/
theorem lemma_2_1_iv {X : Type*} (f : X → X) (S : Set X) (h : X → ℝ) (d C0 : ℝ) (hd : 1 ≤ d)
    (hS : Set.MapsTo f S S) (hnonneg : ∀ Q, 0 ≤ h Q)
    (hrec : ∀ Q, |h (f Q) - d * h Q| ≤ C0 * Real.sqrt (hplus (h Q)))
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S)
    (hinf : (Set.range fun n : ℕ => f^[n] P).Infinite) :
    HasArithDeg (orbitHeight f h P) d :=
  lemma_2_1_iv_proof f S h d C0 hd hS hnonneg hrec hnorth P hP hinf

/-- Lemma 2.1(4), split products of curves: if the two coordinate orbit heights have arithmetic
degrees `d₁` and `d₂`, each is bounded by `m u_n + c` with `m > 0` (Lemma 2.1(3) for the two
projections), and the upper bound `ᾱ ≤ λ₁ = max(d₁, d₂)` holds (Lemma 2.1(1)), then the arithmetic
degree of the product orbit exists and equals `max(d₁, d₂)`. -/
theorem lemma_2_1_iv_product (u u1 u2 : ℕ → ℝ) (d1 d2 m c : ℝ) (hm : 0 < m)
    (h1 : HasArithDeg u1 d1) (h2 : HasArithDeg u2 d2) (hc1 : ∀ n, u1 n ≤ m * u n + c)
    (hc2 : ∀ n, u2 n ≤ m * u n + c) (hup : UpperDegLE u (max d1 d2)) :
    HasArithDeg u (max d1 d2) :=
  lemma_2_1_iv_product_proof u u1 u2 d1 d2 m c hm h1 h2 hc1 hc2 hup

/-! ## Lemma 2.2 -/

/-- Lemma 2.2, the intersection identity: on a finite-dimensional space with a bilinear form `B`
(the intersection form on `NS(X)_ℚ`), let `P` (pullback `f^*`) and `Q` (pushforward `f_*`) satisfy
`Q ∘ P = d · id` with `d ≠ 0` and the projection formula `B(Q x, y) = B(x, P y)`. Then `Q` is
bijective, `P ∘ Q = d · id`, and `B(Q x, Q y) = d B(x, y)`. -/
theorem lemma_2_2 {𝕜 N : Type*} [Field 𝕜] [AddCommGroup N] [Module 𝕜 N] [FiniteDimensional 𝕜 N]
    (B : LinearMap.BilinForm 𝕜 N) (P Q : N →ₗ[𝕜] N) (d : 𝕜) (hd : d ≠ 0)
    (hQP : ∀ x, Q (P x) = d • x) (hproj : ∀ x y, B (Q x) y = B x (P y)) :
    Function.Bijective Q ∧ (∀ x, P (Q x) = d • x) ∧ ∀ x y, B (Q x) (Q y) = d * B x y :=
  lemma_2_2_proof B P Q d hd hQP hproj

/-! ## Lemma 2.4 -/

/-- Lemma 2.4(1) (canonical heights): let `|h_D(f(Q)) - λ h_D(Q)| ≤ C₀ √(h_H⁺(Q))` for all `Q`, and
let the orbit of `P` satisfy `ᾱ_f(P) ≤ λ₁` with `λ > √λ₁`. Then
`ĥ_D(P) = lim h_D(f^n(P)) / λ^n` exists, `ĥ_D(f(P)) = λ ĥ_D(P)`, and if `ĥ_D(P) > 0` and
`h_D ≤ m h_H + c` with `m > 0` (as `m H - D` is ample), then `α̲_f(P) ≥ λ`. -/
theorem lemma_2_4_i {X : Type*} (f : X → X) (hD hH : X → ℝ) (lam lam1 C0 : ℝ) (P : X)
    (hlam : 0 < lam) (hsq : lam1 < lam ^ 2)
    (hrec : ∀ Q, |hD (f Q) - lam * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hup : UpperDegLE (orbitHeight f hH P) lam1) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => hD (f^[n] P) / lam ^ n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ => hD (f^[n] (f P)) / lam ^ n) atTop (𝓝 (lam * L)) ∧
      (0 < L → (∃ m c : ℝ, 0 < m ∧ ∀ Q, hD Q ≤ m * hH Q + c) →
        LowerDegGE (orbitHeight f hH P) lam) :=
  lemma_2_4_i_proof f hD hH lam lam1 C0 P hlam hsq hrec hup

/-- Lemma 2.4(2), the height bound off `𝓔(L)`: suppose `h_H` is bounded below and the points off `E`
are covered by finitely many sets `U_j` (the complements of `Supp(E_j)`) on each of which
`h_H ≤ κ_j h_L + κ_j M_j √(h_H⁺) + γ_j` with `κ_j > 0` (from `L ≡ A_j + E_j`, `A_j` ample). Then
`h_H ≤ c₁ h_L + c₂` off `E` for some `c₁ > 0`. -/
theorem lemma_2_4_ii {X ι : Type*} [Fintype ι] (E : Set X) (U : ι → Set X)
    (hcover : ∀ Q ∉ E, ∃ j, Q ∈ U j) (hH hL : X → ℝ) (b : ℝ) (hb : ∀ Q, -b ≤ hH Q)
    (κ M γ : ι → ℝ) (hκ : ∀ j, 0 < κ j)
    (hloc : ∀ j, ∀ Q ∈ U j,
      hH Q ≤ κ j * hL Q + κ j * M j * Real.sqrt (hplus (hH Q)) + γ j) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ ∀ Q ∉ E, hH Q ≤ c1 * hL Q + c2 :=
  lemma_2_4_ii_proof E U hcover hH hL b hb κ M γ hκ hloc

/-! ## Theorem 2.5 -/

/-- Theorem 2.5(1), elliptic case: `X` is irreducible, T1 and infinite (the points of a surface in
the Zariski topology); `f` maps `S` (the points over `K'`) to itself and `h_H` satisfies
Northcott's finiteness on `S`; `D` is a nef and big eigendivisor, `f^* D ≡ λ₁ D` with `λ₁ > 1`,
giving `|h_D(f(Q)) - λ₁ h_D(Q)| ≤ C₀ √(h_H⁺(Q))`, `h_H ≤ c₁ h_D + c₂` off the closed proper
`f`-invariant set `E = 𝓔(D)` (Lemma 2.4(2)), and `h_D ≤ m h_H + c`. If the forward orbit of
`P ∈ S` is dense, then `α_f(P) = λ₁`. (The upper bound `ᾱ_f(P) ≤ λ₁`, which the paper takes from
Lemma 2.1(1), follows here from these inputs.) -/
theorem thm_2_5_elliptic {X : Type*} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    [Infinite X] (f : X → X) (S E : Set X) (hH hD : X → ℝ) (P : X) (lam1 C0 c1 c2 m c : ℝ)
    (hlam : 1 < lam1) (hS : Set.MapsTo f S S) (hPS : P ∈ S)
    (hnorth : ∀ M : ℝ, {Q ∈ S | hH Q ≤ M}.Finite)
    (hrec : ∀ Q, |hD (f Q) - lam1 * hD Q| ≤ C0 * Real.sqrt (hplus (hH Q)))
    (hc1 : 0 < c1) (habl : ∀ Q ∉ E, hH Q ≤ c1 * hD Q + c2)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c)
    (hEclosed : IsClosed E) (hEne : E ≠ Set.univ) (hEinv : Set.MapsTo f E E)
    (hdense : Dense (Set.range fun n : ℕ => f^[n] P)) :
    HasArithDeg (orbitHeight f hH P) lam1 :=
  thm_2_5_elliptic_proof f S E hH hD P lam1 C0 c1 c2 m c hlam hS hPS hnorth hrec hc1 habl hm hdom hEclosed hEne hEinv hdense

/-- Theorem 2.5(2), hyperbolic case with `λ₂' < 1`: as in `thm_2_5_elliptic`, now with the two
nef isotropic eigendivisors `f^* D₊ ≡ λ₁ D₊` (`λ₁ > 1`) and `f^* D₋ ≡ λ₂' D₋` (`0 < λ₂' < 1`),
their height bounds, `h_H ≤ c₁ (h_{D₊} + h_{D₋}) + c₂` off the closed proper `f`-invariant set
`E = 𝓔(D₊ + D₋)`, and `h_{D₊} ≤ m h_H + c`. If the forward orbit of `P ∈ S` is dense, then
`α_f(P) = λ₁`. (The upper bound `ᾱ_f(P) ≤ λ₁`, which the paper takes from Lemma 2.1(1), follows
here from these inputs.) -/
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
    HasArithDeg (orbitHeight f hH P) lam1 :=
  thm_2_5_hyperbolic_proof f S E hH hP hM P lam1 lam2 C0 c1 c2 m c hlam1 hlam2 hlam2' hS hPS hnorth hrecP hrecM hc1 habl hm hdom hEclosed hEne hEinv hdense

/-! ## Theorem 1.1 (abelian varieties) -/

/-- Section 3, Step 3.3 (the lower bound, in Lean by a route other than the printed Vandermonde
argument): let `T` be a linear operator on a finite-dimensional real normed space (`φ̄` acting on
`Ā(K') ⊗ ℝ`), `v` a vector, and `μ ∈ ℂ` a root of every real polynomial `p` with `p(T) v = 0`
(a root of the minimal polynomial of `T` on the cyclic span of `v`). Then
`‖T^n v‖ ≥ c |μ|^n` for some `c > 0` and all `n`. -/
theorem step_3_3_lower {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V) (μ : ℂ)
    (hμ : ∀ p : Polynomial ℝ, Polynomial.aeval T p v = 0 → Polynomial.aeval μ p = 0) :
    ∃ c > 0, ∀ n : ℕ, c * ‖μ‖ ^ n ≤ ‖(T ^ n) v‖ :=
  step_3_3_lower_proof T v μ hμ

/-- Theorem 1.1, from the inputs of Section 3. `A` is the group `A(K')` of points, the map is
`f(x) = φ(x) + a₀`, and `h` is the Weil height of a symmetric ample `L`. Step 3.2: `π : A → Ā`
(the quotient by `B₁`) intertwines `φ` and `φ̄`, and `b̄` solves `(φ̄ - 1) b̄ = -π(a₀)`. Step 3.3:
`ι : Ā → V` (into `Ā(K') ⊗ ℝ`) intertwines `φ̄` with the linear `T`, the Néron–Tate norm satisfies
`‖ι(y)‖² ≤ h̄(y) + C`, and `μ` is a root of every real polynomial annihilating
`ι(π(P) - b̄)` (from Zariski density, with `|μ| = ρ(φ̄) = ρ(φ)`; the input of Step 3.3 in the branch
`λ₁(f) > 1`, the branch `λ₁(f) = 1` being `lemma_2_1_i`) and `λ₁(f) = |μ|²` (Step 3.1).
Lemma 2.1(3) for the surjective morphism `x ↦ π(x) - b̄` of varieties gives
`h̄(π(x) - b̄) ≤ m h(x) + c`. If the upper bound `ᾱ_f(P) ≤ λ₁(f)` holds, then `α_f(P) = λ₁(f)`. -/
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
    HasArithDeg (orbitHeight (fun x => φ x + a0) h P) lam1 :=
  thm_1_1_proof φ a0 h π φbar hπ b hb hbar ι T hι C hNT m c hm hcomp P μ hμ lam1 hlam hup

/-- Section 3, Step 3.1 (the self-contained upper bound): `A` is the group `A(K')`, `f(x) = φ(x) + a₀`,
`ι : A → V` (into `A(K') ⊗ ℝ`) intertwines `φ` with the linear `T`, the Weil height satisfies
`h ≤ ‖ι(·)‖² + C` (Néron–Tate), and every complex root of the minimal polynomial of `T` has modulus
at most `ρ ≥ 1` (`T` has spectral radius at most `ρ(φ)`). Then `ᾱ_f(P) ≤ ρ²`. -/
theorem step_3_1_upper {A V : Type*} [AddCommGroup A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (φ : A →+ A) (a0 : A) (h : A → ℝ) (ι : A →+ V) (T : V →ₗ[ℝ] V)
    (hι : ∀ x, ι (φ x) = T (ι x)) (C : ℝ) (hNT : ∀ x, h x ≤ ‖ι x‖ ^ 2 + C) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (hspec : ∀ z : ℂ, Polynomial.aeval z (minpoly ℝ T) = 0 → ‖z‖ ≤ ρ) (P : A) :
    UpperDegLE (orbitHeight (fun x => φ x + a0) h P) (ρ ^ 2) :=
  step_3_1_upper_proof φ a0 h ι T hι C hNT ρ hρ hspec P

/-- Theorem 1.1 with the paper's own upper bound (Steps 3.1–3.3), without the cited upper bound:
the inputs of `thm_1_1`, except `hup`, together with the inputs of `step_3_1_upper` for `A`
(`ι_A`, `T_A`, `h ≤ ‖ι_A(·)‖² + C_A`, every complex root of the minimal polynomial of `T_A` of
modulus at most `|μ|`) and `|μ| ≥ 1` (`ρ(φ) ≥ 1`). Then `α_f(P) = λ₁(f) = |μ|²`. -/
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
  subst hlam
  exact thm_1_1 φ a0 h π φbar hπ b hb hbar ι T hι C hNT m c hm hcomp P μ hμ _ rfl
    (step_3_1_upper φ a0 h ιA TA hιA CA hNTA ‖μ‖ hμ1 hspecA P)

/-! ## Theorem 4.1 (Frobenius-twisted automorphisms) -/

/-- Theorem 4.1, Subcase 1 (`σ̃` parabolic, `λ₁(f) = q₁`): `f = σ̃ ∘ F` with `σ̃` and the Frobenius
`F` commuting, the geometric Weil height scales exactly, `h(F(Q)) = q₁ h(Q)`, it is positive off
the constant points `C`, Northcott's finiteness holds on `S = Y(K')`, and `σ̃` maps `S \ C` to
itself. For `P ∈ S \ C` with `ᾱ_f(P) ≤ q₁` (Lemma 2.1(1)), `α_f(P) = q₁`. -/
theorem thm_4_1_parabolic {X : Type*} (σ F : X → X) (S C : Set X) (h : X → ℝ) (q : ℝ)
    (hq : 1 < q) (hcomm : ∀ Q, σ (F Q) = F (σ Q)) (hfrob : ∀ Q, h (F Q) = q * h Q)
    (hσ : Set.MapsTo σ (S \ C) (S \ C)) (hpos : ∀ Q ∈ S \ C, 0 < h Q)
    (hnorth : ∀ M : ℝ, {Q ∈ S | h Q ≤ M}.Finite) (P : X) (hP : P ∈ S \ C)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) h P) q) :
    HasArithDeg (orbitHeight (σ ∘ F) h P) q :=
  thm_4_1_parabolic_proof σ F S C h q hq hcomm hfrob hσ hpos hnorth P hP hup

/-- Theorem 4.1, Subcase 2 (`σ̃` hyperbolic, `λ₁(f) = q₁ μ`), the case `h_{D₊}(P) > 0`: with the
exact identities `h_{D₊}(σ̃(Q)) = μ h_{D₊}(Q)` and `h_{D₊}(F(Q)) = q₁ h_{D₊}(Q)` on the constant
model, `h_{D₊} ≤ m h_H + c` (as `m H - D₊` is ample), `q₁ μ > 1` and `ᾱ_f(P) ≤ q₁ μ`, if
`h_{D₊}(P) > 0` then `α_f(P) = q₁ μ`. -/
theorem thm_4_1_hyperbolic_pos {X : Type*} (σ F : X → X) (hD hH : X → ℝ) (q μ m c : ℝ)
    (hqμ : 1 < q * μ) (hσ : ∀ Q, hD (σ Q) = μ * hD Q) (hfrob : ∀ Q, hD (F Q) = q * hD Q)
    (hm : 0 < m) (hdom : ∀ Q, hD Q ≤ m * hH Q + c) (P : X) (hP : 0 < hD P)
    (hup : UpperDegLE (orbitHeight (σ ∘ F) hH P) (q * μ)) :
    HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) :=
  thm_4_1_hyperbolic_pos_proof σ F hD hH q μ m c hqμ hσ hfrob hm hdom P hP hup

/-- Theorem 4.1, Subcase 2 (`σ̃` hyperbolic on the constant model, `λ₁(f) = q₁ μ`), in full: `X` is
irreducible, T1 and infinite; `f = σ̃ ∘ F` with `σ̃` and the Frobenius `F` commuting; every
positive iterate of `σ̃` has a closed proper fixed locus (`σ̃^r ≠ id`, defined over `𝔽_{q₁}`);
`σ̃` maps `S = Y(K')` to itself and `h_H` satisfies Northcott's finiteness on `S`; the geometric
heights of the eigendivisors scale exactly, `h_{D₊}(σ̃Q) = μ h_{D₊}(Q)`,
`h_{D₋}(σ̃Q) = μ⁻¹ h_{D₋}(Q)`, `h_{D_±}(F(Q)) = q₁ h_{D_±}(Q)`; `h_H ≤ a (h_{D₊} + h_{D₋}) + b` off
`E = 𝓔(D₊ + D₋)` (Lemma 2.4(2)), which `σ̃` maps to itself and whose Frobenius translates have a
closed proper union (`E` is defined over `𝔽̄_q`); `h_{D₊} ≤ m h_H + c` with `m > 0`. If the
forward `f`-orbit of `P ∈ S` is dense, then `h_{D₊}(P) > 0` and `α_f(P) = q₁ μ`. -/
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
    0 < hP P ∧ HasArithDeg (orbitHeight (σ ∘ F) hH P) (q * μ) :=
  thm_4_1_hyperbolic_proof σ F S E hH hP hM P q μ a b m c hq hμ hcomm hfix hS hPS hnorth hσP hσM hfP hfM ha habl hm hdom hEσ hclosed hne hdense

/-! ## Proposition 6.3 (rational surfaces): negative-curve rigidity -/

/-- Proposition 6.3, negative-curve finiteness and polarization rigidity: the negative curves are
indexed by `I`, with classes `v i` spanning `NS(X)_ℝ` (`ρ(X) ≥ 3`), self-intersections `-w i < 0`
(integers) and nonnegative intersections between distinct curves; `f` sends each negative curve to
its image curve; the pullback `T = f^*` scales the form by `deg f = D²`, pulls the image of each
curve back to a positive multiple of it, and to `q` times it off the finite set `S` of curves whose
Frobenius twists are contained in the ramification divisor of `g` (`0 < q = p^e < D`, as
`deg g ≥ 2`). Then there are finitely many
negative curves, and some iterate `f^k` (`k > 0`) fixes every one of them with
`(f^k)^* = D^k · id`. -/
theorem prop_6_3_rigidity {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : I → I) (v : I → V) (B : LinearMap.BilinForm ℝ V) (T : V →ₗ[ℝ] V)
    (q D : ℝ) (hq : 0 < q) (hqD : q < D)
    (hscale : ∀ x y, B (T x) (T y) = D ^ 2 * B x y)
    (hspan : Submodule.span ℝ (Set.range v) = ⊤)
    (w : I → ℕ) (hw : ∀ i, 0 < w i) (hself : ∀ i, B (v i) (v i) = -(w i : ℝ))
    (hpair : ∀ i j, i ≠ j → 0 ≤ B (v i) (v j))
    (hpull : ∀ i, ∃ a : ℝ, 0 < a ∧ T (v (f i)) = a • v i)
    (S : Set I) (hS : S.Finite) (hgood : ∀ i ∉ S, T (v (f i)) = q • v i) :
    Finite I ∧ ∃ k : ℕ, 0 < k ∧ f^[k] = id ∧ T ^ k = (D ^ k) • LinearMap.id :=
  prop_6_3_rigidity_proof f v B T q D hq hqD hscale hspan w hw hself hpair hpull S hS hgood

/-! ## Lemma 6.1 (Perron–Frobenius minimality criterion) -/

/-- Lemma 6.1, the spectral bound of its proof: if `M` is a nonnegative real matrix, `m` a vector
with positive entries and `M m ≤ d_C m` entrywise, then every complex eigenvalue `μ` of `M` has
`|μ| ≤ d_C`. -/
theorem lemma_6_1_spectral {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC : ℝ)
    (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (μ : ℂ) (w : Fin r → ℂ) (hw : w ≠ 0)
    (hev : ∀ i, ∑ j, (M i j : ℂ) * w j = μ * w i) :
    ‖μ‖ ≤ dC :=
  lemma_6_1_spectral_proof M hM m hm dC hMm μ w hw hev

/-- Lemma 6.1: let `W ≠ 0` (the span of the components of reducible fibers modulo the fiber class)
carry a negative definite form `B` (Zariski's lemma), let `T` (`f^*` on `W`) scale `B` by
`deg f = d_C d_η`, and let `T` act through a nonnegative matrix `M` on `ℝ^r` via a surjection
`q : ℝ^r → W`, with `M m ≤ d_C m` for a positive vector `m` (comparison of fiber
multiplicities). Then `d_η ≤ d_C`; so if `d_η > d_C`, the fibration has no reducible fibers. -/
theorem lemma_6_1 {r : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [Nontrivial W] (M : Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (dC dη : ℝ) (hdC : 0 < dC)
    (hdη : 0 < dη) (hMm : ∀ i, ∑ j, M i j * m j ≤ dC * m i) (q : (Fin r → ℝ) →ₗ[ℝ] W)
    (hq : Function.Surjective q) (T : W →ₗ[ℝ] W) (hTq : ∀ v, T (q v) = q (M.mulVec v))
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ w, w ≠ 0 → B w w < 0)
    (hscale : ∀ x y, B (T x) (T y) = (dC * dη) * B x y) :
    dη ≤ dC :=
  lemma_6_1_proof M hM m hm dC dη hdC hdη hMm q hq T hTq B hB hscale

end KawaguchiSilverman
