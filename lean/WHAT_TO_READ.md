# Guide to the Lean 4 Formalization

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Reading order

1. [RegistryChallenge.lean](RegistryChallenge.lean) — Standalone pure-Mathlib file containing all definitions used by the compared main results together with all 24 compared theorem statements (Theorems 1, 2, 4, 5, 6 and Corollary 3 of version 1 of the paper). Imports only Mathlib (zero local imports).
2. [RegistrySolution.lean](RegistrySolution.lean) — Thin public re-export of `BoxGowers` exposing all 24 proved declarations under the exact names of `RegistryChallenge.lean`.
3. [BoxGowers/Defs.lean](BoxGowers/Defs.lean) and [BoxGowers/StatementDefs.lean](BoxGowers/StatementDefs.lean) — Core library definitions matching `RegistryChallenge.lean` identically, plus the definitions used by the supporting lemmas (`Lemma 7`, `Lemma 10`, `Lemma 11`).
4. [BoxGowers/Witnesses.lean](BoxGowers/Witnesses.lean) — Concrete non-vacuous compiled witnesses and definition-agreement checks (`order5LoopOp`, `edgeCovers`, `iterSeqMulDiff_one`, `gowersNorm 1 2`, `IsLTransverse`).
5. [BoxGowers/Paper/Statements.lean](BoxGowers/Paper/Statements.lean) — Complete proofs of all 24 compared main theorems plus the 6 supporting library results (Lemmas 7, 9, 10, 11 and Remark 8).
6. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT.md](AUDIT.md) — Exact mapping from version 1 paper results to Lean declarations and machine-generated kernel axiom audit.

## Proof modules (`BoxGowers/Proofs/`)

- `Lemma7_Gowers.lean` — Finite-interval Gowers nonnegativity, Gowers–Cauchy–Schwarz, triangle inequality, monotonicity, uniform bound, asymmetric and symmetric $L^1$-stability, direct van der Corput ($r = 1$), and Host–Kra nilsequence criterion via diagonal extraction ($r \ge 2$).
- `Remark8_Lacunary.lean` — Lacunary subsequence summability to a.e. vanishing, plus the maximal-ergodic Borel–Cantelli transfer lemma used across the $L^1$-approximation steps (using Mathlib's maximal ergodic theorem directly).
- `Lemma10_EdgeCover.lean` and `Lemma11_Collision.lean` — Exact Gaussian edge-cover identity, $\delta^{|V|/2}$ bound, and cube-vertex separation count.
- `Theorem1_Box.lean` — Inductive Cauchy–Schwarz and padded-Jensen finite-scale box-seminorm bounds (Part (a)) and the free $\mathbb{Z}^{k-1}$-Haar cocycle lift on $X \times U(d)^{H_0}$ (Part (b)).
- `Theorem2_Halfspace.lean` — Martingale-difference cube cancellation via the unique maximum vertex, quantitative $N^{-2^{-(k-1)}}$ decay (Part (a)), forward/backward $L^2$ martingale convergence and pointwise tail reduction (Part (b)), and essential joint half-space tail reduction (Part (c)).
- `Lemma9_CRS.lean` and `Corollary3_Pinsker.lean` — Conditional entropy calculus, non-ergodic reverse-lexicographic entropy identity, half-space tail containment in the Pinsker factor, and joining-free Pinsker reduction for finitely generated abelian actions.
- `Theorem4a_QuasigroupCA.lean`, `Theorem4b_AlgebraicCore.lean`, and `Theorem4_ZeroEnt.lean` — Natural extension filtration builder, bipermutive quasigroup CA exactness and zero $\mathbb{Z}^2$-entropy, order-5 non-associative loop non-isotopy, self-contained Noetherian adjugate Krull intersection, Pontryagin dual filtration with trivial tail, Ledrappier three-dot square convergence, and uniform-limit extension of Leibman's theorem.
- `Theorem5a_GaussianBoost.lean`, `RieszMeasure.lean`, `Theorem5b_RieszCore.lean`, and `Theorem5b_MixedGaussian.lean` — Edge-cover Gowers boosting for arbitrary $\alpha > 0$, nilsequence frequency modulation, pure-point-spectrum convergence of atomic Gaussian factors via recursive $L^1$-telescoping, explicit singular Riesz product construction, Szegő/Gram–Schmidt and Kronecker determinant limits, Kolmogorov extension for stationary Gaussian $\mathbb{Z}^r$-actions, Gaussian mutual-information zero-entropy proof, and full 1D half-space tails.
- `Theorem6a_Mixing.lean` and `Theorem6b_Sharpness.lean` — Quantitative $2^{s+k}$-mixing criterion with polynomial-phase invariance of $U^q$, and the explicit fair Bernoulli product counterexample proving sharpness of $l$-transversality.

## External published inputs

Only two published classical results are taken as explicit named `Prop` hypotheses (zero custom Lean axioms):
- `HostKraLocalCriterion`: B. Host and B. Kra, *J. Anal. Math.* 108 (2009), 219–276 (`doi:10.1007/s11854-009-0024-1`), Prop. 2.2, Def. 2.3, Cor. 2.14.
- `LeibmanNilsequenceConvergence`: A. Leibman, *Ergodic Theory Dynam. Systems* 25 (2005), 201–213 (`doi:10.1017/S0143385704000215`), Thm. A.

## Alternate proof notes

- For $L^1$-approximation transfers in Theorems 2(b), 2(c), 5(a), 5(b), 6(a), and Corollary 3, the Lean proof uses Mathlib's maximal ergodic theorem together with Borel–Cantelli (`ae_eventually_birkhoff_le` in `Remark8_Lacunary.lean`) directly instead of full non-ergodic pointwise Birkhoff convergence; this proves the exact same almost-everywhere vanishing conclusions with standard axioms only.
- For trigonometric polynomial $L^2$-density in Step 4 of Theorem 5(a), the Lean proof uses periodic Stone–Weierstrass approximation on the torus $(\mathbb{R} / 4R\mathbb{Z})^F$, giving the same uniform global bound and $L^2$-density as Fejér means.
- Mathlib's `MeasureTheory`, `ProbabilityTheory`, `GroupTheory.Nilpotent`, `RingTheory.Noetherian`, `PontryaginDual`, and `AddCircle` libraries supply the standard measure-theoretic, probabilistic, and algebraic foundations.

## Verification summary

All checks passed on this exact snapshot under Lean 4.37.1 (`leanprover/lean4:v4.37.1`):
- `bash scripts/check.sh`: clean build, source scan, frozen statement hash verification, and kernel axiom audit across all 30 mapped declarations (all standard axioms only).
- `lake --no-cache comparator --config=comparator.json`: matches all 24 compared declarations in `RegistryChallenge.lean` against `RegistrySolution.lean` under Lean's kernel and nanoda (`Your solution is okay!`).

Copyright (C) Dave Goel 2026–now. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
