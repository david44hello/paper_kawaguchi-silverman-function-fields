# The Kawaguchi–Silverman Conjecture Holds over Global Function Fields for Abelian Varieties and for Frobenius-Factorizable Endomorphisms of Smooth Surfaces

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/TDNQO.RIDJI  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25571980  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25367410  
**Hexagon:** https://hexagonmath.org/2612.04545  

## Summary

Let K be a global function field of characteristic p > 0. The Kawaguchi–Silverman conjecture, transposed from number fields to K (where heights satisfy Northcott finiteness), predicts the following: if f is a surjective endomorphism of a projective variety X over K̄ and P ∈ X(K̄) has Zariski-dense forward orbit, then the arithmetic degree α_f(P) exists and equals the first dynamical degree λ₁(f). Over number fields, the conjecture is known for all surjective endomorphisms of abelian varieties (Silverman) and of projective surfaces (Matsuzawa–Sano–Shibata; Meng–Zhang). Over global function fields, the upper bound ᾱ_f(P) ≤ λ₁(f) is known (Matsuzawa; Xie), and Xie's canonical heights, combined with Northcott finiteness, yield the case of a big leading nef eigendivisor. We prove the conjecture over K for every surjective endomorphism of an abelian variety of any dimension, by a direct characteristic-p argument with Néron–Tate heights on the finitely generated Mordell–Weil group. For smooth projective surfaces of every Kodaira dimension, including quasi-elliptic and quasi-hyperelliptic surfaces in characteristics 2 and 3, we prove it for every Frobenius-factorizable endomorphism f = g ∘ Fᵉ (e ≥ 0, F the relative Frobenius, g finite separable). This class contains all separable endomorphisms (in particular all automorphisms) and all Frobenius-twisted automorphisms g ∘ Fᵉ with g an isomorphism. The factorization hypothesis is not needed on abelian surfaces, on surfaces whose minimal model is hyperelliptic or quasi-hyperelliptic, on ℙ² and Hirzebruch surfaces, when the rescaled pullback (deg f)^(−1/2) f* is an elliptic isometry of NS(X)_ℝ (the surface form of the big-eigendivisor case), when λ₁(f) > deg f, and in further cases on irrational ruled and rational surfaces. The main difficulties absent over number fields are Frobenius-twisted automorphisms, quasi-elliptic and wild elliptic fibrations, and Atiyah-type ruled surfaces. We handle them with a Frobenius-twist isotriviality criterion, a Lorentzian trichotomy on NS(X)_ℝ combined with augmented-base-locus height bounds, Néron-model Jacobians across wild multiple fibers, used to build finite equivariant semiconjugacies from isotrivial elliptic fibrations to split products, and an additive-polynomial trivialization of 𝔾ₐ-torsors on unipotent (Atiyah-type) ruled surfaces.

## Repository Contents

- `paper/kawaguchi_silverman_function_fields_v2.pdf` — Frozen `v2` manuscript PDF (29 pages).
- `paper/kawaguchi_silverman_function_fields_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_kawaguchi-silverman-function-fields/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_kawaguchi-silverman-function-fields/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kawaguchi-silverman-function-fields/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 25 checked statements are proved unconditionally (the arithmetic-degree characterization of Section 1, the lower bound of Lemma 2.1(1), the three iterate-invariance steps of Lemma 2.1(2), the cyclic-vector lower bound of Step 3.3, and the spectral-radius bound of Lemma 6.1), and 18 (the dynamical-degree-one branch of Lemma 2.1(1), the morphism, curve, and split-product steps of Lemma 2.1(3)–(4), the pushforward bilinear-form scaling of Lemma 2.2, both parts of Lemma 2.4, both parts of Theorem 2.5 (giving Theorem 1.3(3)), the Step 3.1 upper bound and both versions of Theorem 1.1, the parabolic and hyperbolic constant-model subcases of Theorem 4.1, the negative-curve rigidity step of Proposition 6.3, and the degree inequality of Lemma 6.1) are proved from the cited upper arithmetic-degree bound from Matsuzawa, 2020, Theorem 1.4 and Xie, 2023, Proposition 2.10 (used in the statements that take it as a premise), together with unformalized height-machine, Northcott-finiteness, Néron–Tate, quotient-abelian-variety, eigendivisor, local-decomposition, Frobenius-scaling, and intersection-form hypotheses established in Sections 2–6 of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems 1.1, 1.2, 1.3(1), (2), and (4), and 4.1, Propositions 2.3, 5.2, 5.3, 6.2, and 6.3, Lemma 5.1, the Bombieri–Mumford classification, Lorentzian trichotomy on the real Néron–Severi space, and dynamical degrees are not formalized as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:01:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981326** (`2026-12-23 16:18:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
