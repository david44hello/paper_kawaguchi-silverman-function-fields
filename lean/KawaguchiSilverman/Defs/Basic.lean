-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Real

/-!
# Arithmetic degrees of height sequences

Let `f : X → X` be a surjective endomorphism of a projective variety over the algebraic closure of
a global function field, `h_H` a Weil height for an ample divisor `H`, and `P` a point. The paper
studies the growth of the orbit heights `n ↦ h_H(f^n(P))` through `h_H⁺ = max(1, h_H)`:

* the upper arithmetic degree `ᾱ_f(P) = limsup (h_H⁺(f^n(P)))^{1/n}`,
* the lower arithmetic degree `α̲_f(P) = liminf (h_H⁺(f^n(P)))^{1/n}`,
* the arithmetic degree `α_f(P)`, the common limit when the two agree.

The paper's geometric objects (projective varieties over `K̄`, Weil heights over function fields,
Néron–Severi groups, abelian varieties and dynamical degrees) and the height comparisons between
them are not built in this formalization. The results are stated for an arbitrary type `X` of
points, a self-map `f : X → X` and real-valued functions on `X` playing the role of heights; the
height-machine and geometric facts that a proof uses enter its statement as explicit hypotheses.

To avoid the junk value of a real `limsup` of an unbounded sequence, the two one-sided degree
bounds are stated directly:
`UpperDegLE u λ` means `limsup (u⁺_n)^{1/n} ≤ λ`, and `LowerDegGE u λ` means
`liminf (u⁺_n)^{1/n} ≥ λ`. `HasArithDeg u λ` means that `(u⁺_n)^{1/n}` converges to `λ`.
-/

@[expose] public section

namespace KawaguchiSilverman

open Filter Topology

/-- `h⁺ = max(1, h)`. -/
def hplus (x : ℝ) : ℝ := max 1 x

/-- The sequence `n ↦ (u⁺_n)^{1/n}` whose limits define the arithmetic degrees. -/
noncomputable def rootSeq (u : ℕ → ℝ) (n : ℕ) : ℝ := hplus (u n) ^ ((n : ℝ)⁻¹)

/-- `limsup_{n → ∞} (u⁺_n)^{1/n} ≤ λ`, i.e. the upper arithmetic degree is at most `λ`. -/
def UpperDegLE (u : ℕ → ℝ) (lam : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, rootSeq u n ≤ lam + ε

/-- `liminf_{n → ∞} (u⁺_n)^{1/n} ≥ λ`, i.e. the lower arithmetic degree is at least `λ`. -/
def LowerDegGE (u : ℕ → ℝ) (lam : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, lam - ε ≤ rootSeq u n

/-- The arithmetic degree exists and equals `λ`: `(u⁺_n)^{1/n} → λ`. -/
def HasArithDeg (u : ℕ → ℝ) (lam : ℝ) : Prop :=
  Tendsto (rootSeq u) atTop (𝓝 lam)

/-- The heights `n ↦ h(f^n(P))` of the forward orbit of `P` under `f`. -/
def orbitHeight {X : Type*} (f : X → X) (h : X → ℝ) (P : X) (n : ℕ) : ℝ :=
  h (f^[n] P)

end KawaguchiSilverman
