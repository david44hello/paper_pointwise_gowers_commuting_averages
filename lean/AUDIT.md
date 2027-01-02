# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoxGowers.Paper.corollary_3_twisted` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.corollary_3_untwisted` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.lemma_10_edgecover` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.lemma_11_collision` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.lemma_7_ab` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.lemma_7_c` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.lemma_9_crs` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.remark_8_lacunary` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_1_a_gowers` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_1_a_l2` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_1_b_cocycle_gowers` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_1_b_cocycle_l2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_a_twisted` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_a_untwisted` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_b_twisted` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_b_untwisted` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_c_twisted` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_2_c_untwisted` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_4_a_exact_convergence` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_4_a_extension` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_4_a_quasigroup_ca` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_4_b_ledrappier_square` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_4_b_principal_algebraic` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_5_a_twisted` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_5_a_untwisted` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_5_b_mixed_gaussian` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_5_b_riesz_separation` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_6_a_inf` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_6_a_s0` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoxGowers.Paper.theorem_6_b_sharpness` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
