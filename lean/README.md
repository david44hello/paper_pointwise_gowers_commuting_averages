<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper (Theorems 1, 2, 4, 5, 6 and Corollary 3) are proved, given two cited theorems from the literature (listed below; no custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_pointwise_gowers_commuting_averages/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper ([doi:10.5281/zenodo.25839070](https://doi.org/10.5281/zenodo.25839070)).

# Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps

This minimal snapshot formalizes all five main theorems (Theorems 1, 2, 4, 5, 6) and Corollary 3 of version 1 of the paper across 24 compared Lean statements in [RegistryChallenge.lean](RegistryChallenge.lean) (proved in [BoxGowers/Paper/Statements.lean](BoxGowers/Paper/Statements.lean), exposed via [RegistrySolution.lean](RegistrySolution.lean), and mapped in [CLAIM_MAP.tsv](CLAIM_MAP.tsv)). Of the 24 compared declarations, 11 are proved unconditionally from Lean's three standard axioms and 13 are proved as explicit deductions from two cited classical theorems in the literature (stated as named `Prop` hypotheses, with no custom Lean axioms and no steps of our own paper left unproved). Supporting Lemmas 7, 9, 10, 11 and Remark 8 (6 additional declarations) are proved in `BoxGowers/Paper/Statements.lean` and omitted from `RegistryChallenge.lean`. See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a walkthrough of the proofs and checks.

## Compared main results (`RegistryChallenge.lean`)

| Paper result | Lean declaration(s) | What is proved | Assumed inputs |
| --- | --- | --- | --- |
| Theorem 1(a) | `theorem_1_a_l2`, `theorem_1_a_gowers` | Universal finite-scale $L^2$ bound (uniform over bounded weights, exact constant $B_k$) and $2^{s+1}$-th Gowers moment bound (exact constant $D_{k,s}$). | None. |
| Theorem 1(b) | `theorem_1_b_cocycle_l2`, `theorem_1_b_cocycle_gowers` | Unconditional one-ratio unitary cocycle twists with exact dimension factors $d^{2^k}$ and $d^{2^{s+k}}$ via the free Haar lift. | None. |
| Theorem 2(a) | `theorem_2_a_untwisted`, `theorem_2_a_twisted` | Quantitative $O(N^{-2^{-(k-1)}})$ decay in squared $L^2$-norm and $2^{s+1}$-th Gowers moments for bounded $\phi$-martingale differences. | None. |
| Theorem 2(b) | `theorem_2_b_untwisted`, `theorem_2_b_twisted` | Pointwise tail reduction to $\mathbb{E}[f_l \mid \mathcal{F}_{-\infty}]$ with vanishing of all $U^{s+1}$, simultaneous nilsequences, and fixed bounded weights. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 2(c) | `theorem_2_c_untwisted`, `theorem_2_c_twisted` | Reduction to the joint half-space tail factor $\Pi_{\mathrm{half},l}(X)$ modulo null sets. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Corollary 3 | `corollary_3_untwisted`, `corollary_3_twisted` | Joining-free full-group Pinsker reduction for finitely generated abelian actions when $T_l$ and $T_l T_m^{-1}$ have infinite order. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 4(a) | `theorem_4_a_extension`, `theorem_4_a_exact_convergence`, `theorem_4_a_quasigroup_ca` | Natural extension tail reduction, exact simultaneous-nilsequence convergence, exact bipermutive quasigroup CA with zero $\mathbb{Z}^2$-entropy on its generating coordinate partition, and explicit order-5 non-associative loop not isotopic to any group. | `theorem_4_a_quasigroup_ca`: None. Extension: Host–Kra (2009). Exact convergence: Host–Kra (2009) and Leibman (2005). |
| Theorem 4(b) | `theorem_4_b_principal_algebraic`, `theorem_4_b_ledrappier_square` | Principal algebraic $\mathbb{Z}^d$-actions via Krull intersection and Pontryagin duality, unrestricted $T_1 T_2$-slot reduction on extensions of Ledrappier's three-dot system, and simultaneous-nilsequence convergence of the 2D square $(T_1, T_2, T_1 T_2)$. | Principal algebraic: Host–Kra (2009). Ledrappier square: Host–Kra (2009) and Leibman (2005). |
| Theorem 5(a) | `theorem_5_a_untwisted`, `theorem_5_a_twisted` | Edge-cover Gowers boosting for arbitrary $\alpha > 0$ logarithmic spectral decay: simultaneous $U^q$ and nilsequence vanishing on products and extensions, plus fixed bounded weights for $\alpha > 1$. | Host–Kra (2009) (`HostKraLocalCriterion`). |
| Theorem 5(b) | `theorem_5_b_mixed_gaussian`, `theorem_5_b_riesz_separation` | Simultaneous-nilsequence convergence for mixed atomic-plus-decaying Gaussian $\mathbb{Z}^r$-actions, and singular symmetric product probability measures $\sigma_{\mathrm{dec}} = \sigma_1^{\otimes (d+1)}$ (realized by the Riesz product $\nu^{\otimes r}$, $0 < \alpha < 1/2$) giving zero $\mathbb{Z}^{d+1}$-entropy and full finite-partition half-space tails for $r = 1$. | `theorem_5_b_riesz_separation`: None. `theorem_5_b_mixed_gaussian`: Host–Kra (2009) and Leibman (2005). |
| Theorem 6(a) | `theorem_6_a_s0`, `theorem_6_a_inf` | Quantitative $2^{s+k}$-mixing criterion ($\beta > 2^{k-1}$) yielding fixed-weight vanishing ($s = 0$) and simultaneous $U^q$ and polynomial-phase vanishing (infinitely many $s \ge 1$). | None. |
| Theorem 6(b) | `theorem_6_b_sharpness` | Explicit fair Bernoulli product counterexample proving sharpness of $l$-transversality even with trivial one-dimensional Pinsker factor $\Pi(T_3)$. | None. |

## Supporting library results (proved in `BoxGowers`, outside `RegistryChallenge.lean`)

| Paper result | Lean declaration(s) | Status | Assumed inputs |
| --- | --- | --- | --- |
| Lemma 7 | `lemma_7_ab`, `lemma_7_c` | Proved in library | `lemma_7_ab` and `lemma_7_c` ($r = 1$): None. `lemma_7_c` ($r \ge 2$): Host–Kra (2009). |
| Remark 8 | `remark_8_lacunary` | Proved in library | None. |
| Lemma 9 | `lemma_9_crs` | Proved in library | None. |
| Lemma 10 | `lemma_10_edgecover` | Proved in library | None. |
| Lemma 11 | `lemma_11_collision` | Proved in library | None. |

## What is assumed

Two published classical theorems from the literature are stated explicitly as `Prop` hypotheses in [RegistryChallenge.lean](RegistryChallenge.lean) and [BoxGowers/Defs.lean](BoxGowers/Defs.lean) (zero custom Lean axioms); these two external results are not proved in this repository:

1. **`HostKraLocalCriterion`** — B. Host and B. Kra, *Uniformity seminorms on $\ell^\infty$ and applications*, J. Anal. Math. 108 (2009), 219–276 ([doi:10.1007/s11854-009-0024-1](https://doi.org/10.1007/s11854-009-0024-1)), Proposition 2.2, Definition 2.3, and Corollary 2.14. Used for the nilsequence conclusions in Theorems 2(b)–(c), Corollary 3, Theorems 4(a)–(b), and Theorems 5(a)–(b).
2. **`LeibmanNilsequenceConvergence`** — A. Leibman, *Pointwise convergence of ergodic averages for polynomial sequences of translations on a nilmanifold*, Ergodic Theory Dynam. Systems 25 (2005), 201–213 ([doi:10.1017/S0143385704000215](https://doi.org/10.1017/S0143385704000215)), Theorem A. Used for Cesàro convergence of basic $s$-step nilsequences in `theorem_4_a_exact_convergence`, `theorem_4_b_ledrappier_square`, and `theorem_5_b_mixed_gaussian`.

Every proof step contributed by this paper is proved directly in Lean 4 on top of Mathlib.

## How to verify

Install Lean 4 (`elan`) matching [lean-toolchain](lean-toolchain) (`leanprover/lean4:v4.37.1`) and run from inside `lean/`:

```sh
bash scripts/check.sh && lake --no-cache comparator --config=comparator.json
```

Expected final output: `Your solution is okay!` (and every theorem in `CLAIM_MAP.tsv` depends only on Lean's three standard axioms).

## License

Copyright (C) Dave Goel 2026–now. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
