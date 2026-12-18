# Lean proofs: the Kawaguchi–Silverman conjecture over global function fields

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kawaguchi-silverman-function-fields).

Lean 4 proves, with Lean's three standard axioms only and no custom axioms, the dynamical and linear-algebraic arguments of the paper, from height-machine and geometric facts that enter as explicit hypotheses:

- **Theorem 1.1** (abelian varieties): the deduction of Steps 3.1–3.3, from the quotient and translation data of Step 3.2, the Néron–Tate comparisons on the Mordell–Weil groups, the spectral bound for the endomorphism on `A(K') ⊗ ℝ`, and the root of the minimal polynomial that the paper obtains from Zariski density.
- **Theorem 2.5** (= Theorem 1.3(3)), the elliptic case and the hyperbolic case with `λ₂' < 1`: from Northcott finiteness, the one-step height bounds for the nef eigendivisors and the height bound off their exceptional curves (Lemma 2.4(2)).
- **Theorem 4.1, Subcase 2** (Frobenius-twisted hyperbolic automorphisms of a constant model), from the exact scaling of the eigendivisor heights, the fixed loci and the Frobenius translates of the exceptional curves.
- **Proposition 6.3**, the negative-curve rigidity step: finitely many negative curves and `(f^k)^* = (deg f)^{k/2}` for some `k ≥ 1`, from the intersection and ramification facts of its proof.
- **Lemma 2.1** (1)–(4), the intersection identity of **Lemma 2.2**, **Lemma 2.4** (1)–(2), Steps 3.1 and 3.3, the first step of Subcase 2 and Subcase 1 of **Theorem 4.1**, and **Lemma 6.1**.

Theorem 1.2, Theorem 1.3(1), (2), (4), Proposition 2.3 and the remaining case analyses of Sections 4–6 are not formalized. What is proved, what each result assumes, what is outside the formalization, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 27 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
