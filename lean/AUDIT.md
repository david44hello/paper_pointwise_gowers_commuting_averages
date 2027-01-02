# Axiom and Coverage Audit

All 30 compared declarations in `BoxGowers.Paper` (`BoxGowers/Paper/Statements.lean`, matched bit-for-bit against `Challenge.lean`) were audited via `PrintAxioms.lean` on Lean 4.37.1 (`leanprover/lean4:v4.37.1`).

- **Total compared declarations:** 30
- **Unconditional (`PROVED`):** 16
- **Conditional on published classical theorems (`PROVED GIVEN`):** 14
- **Custom Lean `axiom` declarations:** 0
- **Own paper arguments left unproved:** 0
- **Standard axioms used:** `propext`, `Classical.choice`, `Quot.sound` only

| Paper ref | Declaration | Status | Lean axioms | Explicit published inputs |
| --- | --- | --- | --- | --- |
| Theorem 1(a) (L2) | `BoxGowers.Paper.theorem_1_a_l2` | PROVED | standard only | None |
| Theorem 1(a) (Gowers) | `BoxGowers.Paper.theorem_1_a_gowers` | PROVED | standard only | None |
| Theorem 1(b) (L2 cocycle) | `BoxGowers.Paper.theorem_1_b_cocycle_l2` | PROVED | standard only | None |
| Theorem 1(b) (Gowers cocycle) | `BoxGowers.Paper.theorem_1_b_cocycle_gowers` | PROVED | standard only | None |
| Theorem 2(a) (untwisted) | `BoxGowers.Paper.theorem_2_a_untwisted` | PROVED | standard only | None |
| Theorem 2(a) (twisted) | `BoxGowers.Paper.theorem_2_a_twisted` | PROVED | standard only | None |
| Theorem 2(b) (untwisted) | `BoxGowers.Paper.theorem_2_b_untwisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 2(b) (twisted) | `BoxGowers.Paper.theorem_2_b_twisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 2(c) (untwisted) | `BoxGowers.Paper.theorem_2_c_untwisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 2(c) (twisted) | `BoxGowers.Paper.theorem_2_c_twisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Corollary 3 (untwisted) | `BoxGowers.Paper.corollary_3_untwisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Corollary 3 (twisted) | `BoxGowers.Paper.corollary_3_twisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 4(a) (extension) | `BoxGowers.Paper.theorem_4_a_extension` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 4(a) (exact conv.) | `BoxGowers.Paper.theorem_4_a_exact_convergence` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`), `LeibmanNilsequenceConvergence` (`[Leibman]`) |
| Theorem 4(a) (quasigroup CA) | `BoxGowers.Paper.theorem_4_a_quasigroup_ca` | PROVED | standard only | None |
| Theorem 4(b) (principal alg.) | `BoxGowers.Paper.theorem_4_b_principal_algebraic` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 4(b) (Ledrappier) | `BoxGowers.Paper.theorem_4_b_ledrappier_square` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`), `LeibmanNilsequenceConvergence` (`[Leibman]`) |
| Theorem 5(a) (untwisted) | `BoxGowers.Paper.theorem_5_a_untwisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 5(a) (twisted) | `BoxGowers.Paper.theorem_5_a_twisted` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`) |
| Theorem 5(b) (mixed Gaussian) | `BoxGowers.Paper.theorem_5_b_mixed_gaussian` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`), `LeibmanNilsequenceConvergence` (`[Leibman]`) |
| Theorem 5(b) (Riesz sep.) | `BoxGowers.Paper.theorem_5_b_riesz_separation` | PROVED | standard only | None |
| Theorem 6(a) (`s = 0`) | `BoxGowers.Paper.theorem_6_a_s0` | PROVED | standard only | None |
| Theorem 6(a) (inf. many `s`) | `BoxGowers.Paper.theorem_6_a_inf` | PROVED | standard only | None |
| Theorem 6(b) (sharpness) | `BoxGowers.Paper.theorem_6_b_sharpness` | PROVED | standard only | None |
| Lemma 7(a)–(b) | `BoxGowers.Paper.lemma_7_ab` | PROVED | standard only | None |
| Lemma 7(c) | `BoxGowers.Paper.lemma_7_c` | PROVED GIVEN | standard only | `HostKraLocalCriterion` (`[HK]`, for `r >= 2` only) |
| Remark 8 | `BoxGowers.Paper.remark_8_lacunary` | PROVED | standard only | None |
| Lemma 9 | `BoxGowers.Paper.lemma_9_crs` | PROVED | standard only | None |
| Lemma 10 | `BoxGowers.Paper.lemma_10_edgecover` | PROVED | standard only | None |
| Lemma 11 | `BoxGowers.Paper.lemma_11_collision` | PROVED | standard only | None |
