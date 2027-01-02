<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given two cited theorems from the literature (listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pointwise_gowers_commuting_averages/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_pointwise_gowers_commuting_averages).

The ten numbered results (Theorems 1, 2, 4, 5, 6; Corollary 3; Lemmas 7, 9, 10, 11) and Remark 8 of the paper are formalized across 30 compared Lean statements in [Statements.lean](BoxGowers/Paper/Statements.lean) (matched against [Challenge.lean](Challenge.lean) and listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)). Of these 30 statements, 16 are proved unconditionally from Lean's three standard axioms and 14 are proved as explicit deductions from two cited classical theorems in the literature (stated as named hypotheses, with no custom Lean axioms and no steps of our own paper left unproved). See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a walkthrough of the proofs and checks.

## Results covered

| Paper result | Lean declaration(s) | What is proved | Assumed inputs |
| --- | --- | --- | --- |
| Theorem 1(a) | `theorem_1_a_l2`, `theorem_1_a_gowers` | Universal finite-scale L2 bound (uniform over bounded weights, exact constant B_k) and 2^(s+1)-th Gowers moment bound (exact constant D_{k,s}). | None. |
| Theorem 1(b) | `theorem_1_b_cocycle_l2`, `theorem_1_b_cocycle_gowers` | Unconditional one-ratio unitary cocycle twists with exact dimension factors d^(2^k) and d^(2^(s+k)) via the free Haar lift. | None. |
| Theorem 2(a) | `theorem_2_a_untwisted`, `theorem_2_a_twisted` | Quantitative O(N^(-2^(-(k-1)))) decay in squared L2-norm and 2^(s+1)-th Gowers moments for bounded phi-martingale differences. | None. |
| Theorem 2(b) | `theorem_2_b_untwisted`, `theorem_2_b_twisted` | Pointwise tail reduction to E[f_l | F_{-infty}] with vanishing of all U^(s+1), simultaneous nilsequences, and fixed bounded weights. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 2(c) | `theorem_2_c_untwisted`, `theorem_2_c_twisted` | Reduction to the joint half-space tail factor Pi_{half,l}(X) modulo null sets. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Corollary 3 | `corollary_3_untwisted`, `corollary_3_twisted` | Joining-free full-group Pinsker reduction for finitely generated abelian actions when T_l and T_l T_m^(-1) have infinite order. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 4(a) | `theorem_4_a_extension`, `theorem_4_a_exact_convergence`, `theorem_4_a_quasigroup_ca` | Natural extension tail reduction, exact simultaneous-nilsequence convergence, exact zero-Z^2-entropy bipermutive quasigroup CA, and explicit order-5 non-associative loop not isotopic to any group. | `theorem_4_a_quasigroup_ca`: None. Extension: Host–Kra (2009). Exact convergence: Host–Kra (2009) and Leibman (2005). |
| Theorem 4(b) | `theorem_4_b_principal_algebraic`, `theorem_4_b_ledrappier_square` | Principal algebraic Z^d-actions via Krull intersection and Pontryagin duality, unconditional T_1 T_2-slot reduction on extensions of Ledrappier's three-dot system, and simultaneous-nilsequence convergence of the 2D square (T_1, T_2, T_1 T_2). | Principal algebraic: Host–Kra (2009). Ledrappier square: Host–Kra (2009) and Leibman (2005). |
| Theorem 5(a) | `theorem_5_a_untwisted`, `theorem_5_a_twisted` | Edge-cover Gowers boosting for arbitrary alpha > 0 logarithmic spectral decay: simultaneous U^q and nilsequence vanishing on products and extensions, plus fixed bounded weights for alpha > 1. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 5(b) | `theorem_5_b_mixed_gaussian`, `theorem_5_b_riesz_separation` | Simultaneous-nilsequence convergence for mixed atomic-plus-decaying Gaussian Z^r-actions, and explicit singular Riesz product nu^(otimes r) (0 < alpha < 1/2) giving zero Z^r-entropy and full finite-partition half-space tails for r = 1. | `theorem_5_b_riesz_separation`: None. `theorem_5_b_mixed_gaussian`: Host–Kra (2009) and Leibman (2005). |
| Theorem 6(a) | `theorem_6_a_s0`, `theorem_6_a_inf` | Quantitative 2^(s+k)-mixing criterion (beta > 2^(k-1)) yielding fixed-weight vanishing (s = 0) and simultaneous U^q and polynomial-phase vanishing (infinitely many s >= 1). | None. |
| Theorem 6(b) | `theorem_6_b_sharpness` | Explicit fair Bernoulli product counterexample proving sharpness of l-transversality even with trivial one-dimensional Pinsker factor Pi(T_3). | None. |
| Lemma 7 | `lemma_7_ab`, `lemma_7_c` | Finite-interval Gowers norm properties, asymmetric and symmetric L1-stability, direct van der Corput (r = 1), and Host–Kra nilsequence criterion (r >= 2). | `lemma_7_ab` and `lemma_7_c` (r = 1): None. `lemma_7_c` (r >= 2): Host–Kra (2009). |
| Remark 8 | `remark_8_lacunary` | Lacunary subsequence summability to full-sequence a.e. vanishing. | None. |
| Lemma 9 | `lemma_9_crs` | Reverse-lexicographic entropy identity without ergodicity and half-space tail containment T_phi(P) <= Pi_G(X). | None. |
| Lemma 10 | `lemma_10_edgecover` | Exact graph edge-cover identity for centered Gaussian exponentials and delta^(|V|/2) bound. | None. |
| Lemma 11 | `lemma_11_collision` | Cube-vertex separation collision count bounded by 6^(m+1) N^(m - 1/2). | None. |

## What is assumed

Two published classical theorems from the literature are stated explicitly as `Prop` hypotheses in [BoxGowers/Defs.lean](BoxGowers/Defs.lean) (no custom Lean `axiom` declarations); these two external results are not proved in this repository:

1. **`HostKraLocalCriterion`** — B. Host and B. Kra, *Uniformity seminorms on l^infinity and applications*, J. Anal. Math. 108 (2009), 219–276 (Proposition 2.2, Definition 2.3, and Corollary 2.14): existence of the local uniformity seminorm along a sequence satisfying property P(r) (r >= 2) and its control of averages weighted by (r - 1)-step nilsequences. Used only in Lemma 7(c) (r >= 2) and results invoking it for nilsequence conclusions.
2. **`LeibmanNilsequenceConvergence`** — A. Leibman, *Pointwise convergence of ergodic averages for polynomial sequences of translations on a nilmanifold*, Ergodic Theory Dynam. Systems 25 (2005), 201–213 (Theorem A): Cesaro averages of basic s-step nilsequences converge. Used only in Theorems 4(a), 4(b), and 5(b) for convergence of the constant-factor / atomic-factor nilsequence averages.

Every proof step contributed by this paper—including finite-interval Gowers monotonicity and asymmetric L1-stability, the free Haar unitary cocycle lift, half-space martingale cube cancellation, non-ergodic reverse-lexicographic entropy and Pinsker containment, exactness and zero Z^2-entropy of bipermutive quasigroup cellular automata and non-isotopy of the order-5 loop, Noetherian Krull intersection and Pontryagin duality for algebraic Z^d-actions and Ledrappier's square, the Gaussian edge-cover identity and lattice collision bound, edge-cover Gowers boosting, atomic Gaussian pure-point-spectrum convergence, the singular Riesz product construction with Szego/Kronecker/mutual-information zero entropy and full 1D half-space tails, quantitative multiple mixing, and the Bernoulli sharpness counterexample—is proved directly in Lean 4 on top of Mathlib.

## How to verify

Install Lean 4 (`elan`) matching [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.37.1`) and run from inside `lean/`:

```sh
lake build BoxGowers && lake env lean PrintAxioms.lean && lake --no-cache comparator
```

Expected final output: `Your solution is okay!` (and every theorem in `PrintAxioms.lean` depends only on Lean's three standard axioms).

## License

Copyright (C) Dave Goel 2026–now. All rights reserved.
