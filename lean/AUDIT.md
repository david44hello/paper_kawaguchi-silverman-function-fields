# Kernel axiom audit

Lean reported dependencies for 25 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `KawaguchiSilverman.lemma_2_1_i` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_i_lower` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_ii` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_ii_dense` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_ii_seq` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_iii` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_iii_finite` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_iv` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_1_iv_product` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_2` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_4_i` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_2_4_ii` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_6_1` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.lemma_6_1_spectral` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.prop_6_3_rigidity` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.sec1_hasArithDeg_iff` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.step_3_1_upper` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.step_3_3_lower` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_1_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_1_1_selfcontained` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_2_5_elliptic` | 7, 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_2_5_hyperbolic` | 8, 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_4_1_hyperbolic` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_4_1_hyperbolic_pos` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `KawaguchiSilverman.thm_4_1_parabolic` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
