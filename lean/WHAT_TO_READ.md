# What to read

This folder proves in Lean 4 the dynamical and linear-algebraic arguments by which the paper proves the Kawaguchi–Silverman conjecture over global function fields: the deduction of Theorem 1.1 for abelian varieties, Theorem 2.5 (the elliptic case and the hyperbolic case with `λ₂' < 1`, which is Theorem 1.3(3)), and the lemmas of Sections 2, 3, 4 and 6 listed below. The paper's geometric objects — projective varieties over `K̄`, Weil heights over function fields, Néron–Severi groups, abelian varieties and their quotients, and dynamical degrees — and the height comparisons between them are not built here. The results are stated for an arbitrary type of points, a self-map and real-valued functions playing the role of heights, and the height-machine and geometric facts that each proof uses enter its statement as explicit, named hypotheses. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`KawaguchiSilverman/Defs/Basic.lean`:

- `hplus x = max 1 x` is `h⁺`.
- `rootSeq u n = (hplus (u n))^(1/n)`; for a sequence `u` of orbit heights `h_H(f^n(P))` its limsup and liminf are the upper and lower arithmetic degrees `ᾱ_f(P)` and `α̲_f(P)`.
- `UpperDegLE u λ` says `limsup rootSeq u ≤ λ`, and `LowerDegGE u λ` says `liminf rootSeq u ≥ λ`, each written as "for every `ε > 0`, eventually". `HasArithDeg u λ` says that `rootSeq u` converges to `λ`: the arithmetic degree exists and equals `λ`.
- `orbitHeight f h P n = h(f^n(P))`.

Where the paper uses a Zariski-dense forward orbit, the space of points carries a topology that is irreducible and T1 (as the Zariski topology on the points of a variety of positive dimension over an algebraically closed field is), and the orbit is dense in it.

## Proved

Each item names the theorem, what it assumes beyond its own variables, and what it proves.

Main results:

- **Theorem 1.1** (`thm_1_1_selfcontained`). Inputs: on the groups of points `A(K')` and `Ā(K')`, the map `f(x) = φ(x) + a₀` with `φ` additive; the quotient homomorphism `π` and `φ̄` with `π ∘ φ = φ̄ ∘ π`, and `b̄` with `φ̄(b̄) - b̄ = -π(a₀)` (Step 3.2); additive maps `ι_A`, `ι` into finite-dimensional real normed spaces (`A(K') ⊗ ℝ`, `Ā(K') ⊗ ℝ`) carrying `φ`, `φ̄` to linear maps `T_A`, `T`; the Néron–Tate comparisons `h ≤ ‖ι_A(·)‖² + C_A` and `‖ι(·)‖² ≤ h̄ + C`; the height comparison `h̄(π(x) - b̄) ≤ m h(x) + c` with `m > 0`; a complex number `μ` that is a root of every real polynomial annihilating `ι(π(P) - b̄)` (the paper derives this from the Zariski density of the orbit, Step 3.3); every complex root of the minimal polynomial of `T_A` of modulus at most `|μ|`; `|μ| ≥ 1`; and `λ₁ = |μ|²`. Proves: the arithmetic degree of `f` at `P` exists and equals `λ₁`. It uses no cited upper bound. `thm_1_1` proves the same with the cited upper bound of Lemma 2.1(1) in place of the inputs on `A(K') ⊗ ℝ`. In the branch `λ₁ = 1` the paper needs neither the quotient nor `μ`: `step_3_1_upper` with `ρ = 1` gives `ᾱ_f(P) ≤ 1`, and `lemma_2_1_i` then gives `α_f(P) = 1`.
- **Theorem 2.5(1)**, elliptic case (`thm_2_5_elliptic`). Inputs: `f` maps the set `S` of points over `K'` to itself; Northcott finiteness of `h_H` on `S`; a function `h_D` (the height of a nef and big eigendivisor `D` with `f^*D ≡ λ₁ D`, `λ₁ > 1`) with `|h_D(f(Q)) - λ₁ h_D(Q)| ≤ C₀ √(h_H⁺(Q))`; `h_H ≤ c₁ h_D + c₂` with `c₁ > 0` off a closed proper set `E` that `f` maps to itself (Lemma 2.4(2) for `E = 𝓔(D)`); `h_D ≤ m h_H + c` with `m > 0`; `P ∈ S` with dense forward orbit in an infinite, irreducible T1 space of points. Proves: the arithmetic degree exists and equals `λ₁`.
- **Theorem 2.5(2)**, hyperbolic case (`thm_2_5_hyperbolic`). The same inputs with two functions `h_{D₊}`, `h_{D₋}` (eigenvalues `λ₁ > 1` and `0 < λ₂' < 1`) and `h_H ≤ c₁ (h_{D₊} + h_{D₋}) + c₂` off `E`. Proves: the arithmetic degree exists and equals `λ₁`.

In both cases of Theorem 2.5, the upper bound `ᾱ_f(P) ≤ λ₁` follows from the inputs, so neither theorem uses the cited upper bound of Lemma 2.1(1).

Lemmas:

- **Section 1** (`sec1_hasArithDeg_iff`): the arithmetic degree exists and equals `λ` exactly when the upper degree is at most `λ` and the lower degree is at least `λ`.
- **Lemma 2.1(1)** (`lemma_2_1_i_lower`): `α̲_f(P) ≥ 1`. (`lemma_2_1_i`): given the cited upper bound, if `λ₁ = 1` the arithmetic degree is `1`.
- **Lemma 2.1(2)** (`lemma_2_1_ii`, with `lemma_2_1_ii_seq` and `lemma_2_1_ii_dense`): for `f` continuous and surjective on an irreducible space, `k ≥ 1` and `λ > 0`, the conjecture with value `λ` for `f` at all points with dense orbit is equivalent to the conjecture with value `λ^k` for `f^k`.
- **Lemma 2.1(3)** (`lemma_2_1_iii`, `lemma_2_1_iii_finite`): under `π ∘ f = f_Y ∘ π` and `h_Y(π(Q)) ≤ m h_X(Q) + c` with `m > 0`, the lower and upper degrees compare; with comparisons in both directions the arithmetic degrees agree.
- **Lemma 2.1(4)** (`lemma_2_1_iv`): with Northcott finiteness and `|h(f(Q)) - d h(Q)| ≤ C₀ √(h⁺(Q))`, `d ≥ 1`, a point of infinite orbit has arithmetic degree `d`. (`lemma_2_1_iv_product`): the split-product statement, given the coordinate comparisons and the cited upper bound.
- **Lemma 2.2** (`lemma_2_2`): from the projection formula and `f_* f^* = (deg f)`, `f_*` is bijective, `f^* f_* = (deg f)` and `(f_*Z)·(f_*W) = (deg f)(Z·W)`.
- **Lemma 2.4(1)** (`lemma_2_4_i`): given the one-step bound, `λ > 0`, `λ² > λ₁` and the cited upper bound, the canonical height `lim h_D(f^n(P))/λ^n` exists and scales by `λ` under `f`; if it is positive and `h_D ≤ m h_H + c` with `m > 0`, then `α̲_f(P) ≥ λ`.
- **Lemma 2.4(2)** (`lemma_2_4_ii`): from local bounds `h_H ≤ κ_j h_L + κ_j M_j √(h_H⁺) + γ_j` with `κ_j > 0` on finitely many sets covering the complement of `E`, and `h_H` bounded below, `h_H ≤ c₁ h_L + c₂` off `E` with `c₁ > 0`.
- **Step 3.1** (`step_3_1_upper`): `ᾱ_f(P) ≤ ρ²` for `f(x) = φ(x) + a₀` when `h ≤ ‖ι(·)‖² + C` and every complex root of the minimal polynomial of `T` has modulus at most `ρ ≥ 1`.
- **Step 3.3** (`step_3_3_lower`): for a linear operator `T` on a finite-dimensional real normed space and a vector `v`, if `μ` is a root of every real polynomial `p` with `p(T)v = 0`, then `‖Tⁿv‖ ≥ c|μ|ⁿ` for some `c > 0`.
- **Theorem 4.1, Subcase 1** (`thm_4_1_parabolic`): with `f = σ ∘ F`, `σ` and `F` commuting, `h(F(Q)) = q h(Q)`, `h > 0` off the constant points, Northcott finiteness and the cited upper bound, the arithmetic degree is `q`.
- **Theorem 4.1, Subcase 2** (`thm_4_1_hyperbolic`): on the constant model, with the points forming an infinite, irreducible T1 space, `f = σ ∘ F`, `σ` and `F` commuting, every positive iterate of `σ` having a closed proper fixed locus, `σ` mapping the set `S` of points over `K'` (which contains `P`) to itself, Northcott finiteness on `S`, the exact scalings `h_{D₊}(σ(Q)) = μ h_{D₊}(Q)`, `h_{D₋}(σ(Q)) = μ⁻¹ h_{D₋}(Q)`, `h_{D_±}(F(Q)) = q h_{D_±}(Q)` with `q, μ > 1`, `h_H ≤ a (h_{D₊} + h_{D₋}) + b` with `a > 0` off a set `E` that `σ` maps to itself and whose Frobenius translates have a closed proper union, `h_{D₊} ≤ m h_H + c` with `m > 0`, and a dense forward orbit: `h_{D₊}(P) > 0` and the arithmetic degree is `qμ`. It uses no cited upper bound.
- **Theorem 4.1, Subcase 2, the step from `h_{D₊}(P) > 0`** (`thm_4_1_hyperbolic_pos`): with `h_{D₊}(σ(Q)) = μ h_{D₊}(Q)`, `h_{D₊}(F(Q)) = q h_{D₊}(Q)`, `qμ > 1`, `h_{D₊} ≤ m h_H + c` with `m > 0` and the cited upper bound, the arithmetic degree is `qμ`.
- **Proposition 6.3, negative-curve rigidity** (`prop_6_3_rigidity`): if the classes of the negative curves span, have negative integral self-intersections and meet each other nonnegatively, `T = f^*` scales the form by `D²`, and `T` pulls the image of each negative curve back to a positive multiple of it — `q` times it off the finite set of curves whose Frobenius twists are contained in the ramification divisor, with `0 < q < D` — then there are finitely many negative curves and some iterate `f^k` (`k > 0`) fixes each of them with `T^k = D^k · id`.
- **Lemma 6.1** (`lemma_6_1`): for `d_C, d_η > 0`, if `T` scales a negative definite form on `W ≠ 0` by `d_C d_η` and acts through a nonnegative matrix `M` with `M m ≤ d_C m` for a positive vector `m`, then `d_η ≤ d_C`. (`lemma_6_1_spectral`): every complex eigenvalue of such `M` has modulus at most `d_C`.

## What is taken as given

- **The upper bound of Lemma 2.1(1)**, `ᾱ_f(P) ≤ λ₁(f)`: cited by the paper from Matsuzawa (2020), Theorem 1.4, Remark 1.14 and Appendix B, and Xie (2023), Proposition 2.10. It is a hypothesis of `lemma_2_1_i`, `lemma_2_1_iv_product`, `lemma_2_4_i`, `thm_1_1`, `thm_4_1_parabolic` and `thm_4_1_hyperbolic_pos` only.
- **The height machine over function fields** (Lang, *Fundamentals of Diophantine Geometry*, 1983, Chapters 4–5): Northcott finiteness on the points over a finite extension; the algebraic-equivalence bound, in the form of the one-step bounds `|h_D(f(Q)) - λ h_D(Q)| ≤ C₀ √(h_H⁺(Q))`; functoriality and ampleness comparisons `h_Y ∘ π ≤ m h_X + c`, `h_D ≤ m h_H + c`; the Néron–Tate comparisons.
- **The augmented base locus** (Birkar 2017, Theorem 1.3): the local decompositions behind `lemma_2_4_ii`, and the resulting bound off `𝓔(D)` used in Theorem 2.5.
- **The geometric reductions of the paper**: the quotient and translation of Step 3.2; the root `μ` from Zariski density (Step 3.3); `λ₁(f) = |μ|²` and `ρ(φ) ≥ 1` (Step 3.1, Mumford, *Abelian Varieties*, §§19–21); the spectral radius of `φ` on `A(K') ⊗ ℝ`; the Frobenius scaling of geometric heights on constant models and their positivity off constant points (Theorem 4.1); Zariski's lemma, the scaling of the intersection form and the coefficient matrix of `f^*` (Lemma 6.1).

## Not formalized

Proposition 2.3 (Frobenius-twist isotriviality); the finiteness and flatness of Lemma 2.2; the Lorentzian trichotomy of Section 2.3; Theorem 4.1 as a whole; Lemma 5.1; Propositions 5.2, 5.3 and 6.2, and Proposition 6.3 outside its rigidity step; and Theorems 1.2 and 1.3(1), (2), (4) as wholes. These rest on the Bombieri–Mumford classification, Hilbert and Isom schemes, intersection theory on surfaces and Néron models, which are not built here. CLAIM_MAP.tsv lists the smaller parts that are not formalized.

## Other routes

- Step 3.3: the printed proof expands `φ̄ⁿ(P̄)` in Jordan form and uses a Vandermonde determinant. Lean instead defines the linear functional `p(T)v ↦ p(μ)` on the cyclic span of `v`, which is well defined by the hypothesis on `μ` and bounded because the span is finite-dimensional.
- Theorem 2.5: Lean bounds the two eigenheights directly instead of using canonical heights and the estimates (2.1)–(2.3). For each growth rate between 1 and `λ₁`, the expanding height eventually exceeds both the contracting height and a large constant, and from then on grows at least at that rate. A common upper bound for both eigenheights, growing at any rate above `λ₁`, gives the upper bound `ᾱ_f(P) ≤ λ₁`, so Lemma 2.1(1) is not cited. The elliptic case takes the contracting height to be zero.
- Step 3.1: the printed proof bounds `‖φⁿ‖` through the Jordan form. Lean applies Gelfand's spectral radius formula to the matrix of `T` viewed over `ℂ`, whose spectrum lies among the complex roots of the minimal polynomial.
- Lemma 2.1(4): Lean derives the upper bound from the one-step bound, for every `d ≥ 1`, instead of citing Lemma 2.1(1). The hypothesis `h ≥ 0` is not used.
- Theorem 4.1, Subcase 2: the paper applies the proof of Theorem 2.5(2) to `σ`; Lean argues directly. A repeated point of the `σ`-orbit would put the twisted orbit into a closed proper fixed locus, and the Frobenius translates of `E` keep the twisted orbit out of `E`; Northcott finiteness and the contracting height then force `h_{D₊}(P) > 0`, and the upper bound comes from the exact scalings.
- Lemma 6.1: Lean bounds `Mⁿv` entrywise by `K dCⁿ m` directly instead of passing through eigenvalues.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 25 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32.

`lake comparator` accepted all 25 statements in standard and `--paranoid` modes, with NanoDa 0.4.32. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
