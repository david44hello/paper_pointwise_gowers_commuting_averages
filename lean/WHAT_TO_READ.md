# Guide to the Lean 4 Formalization

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Reading order

1. [BoxGowers/Defs.lean](BoxGowers/Defs.lean) — All core mathematical definitions: parity conjugation, iterated multiplicative differences, normalized finite-interval Gowers seminorms, compact s-step nilmanifolds and nilsequences, commuting probability-preserving systems, unitary cocycle iterates, l-transverse homomorphisms, covariant filtrations, essential joint half-space tail `piHalf` modulo null sets, Shannon and dynamical entropy, full-group Pinsker factor, quasigroup cellular automata, the explicit order-5 loop, Laurent rings, Ledrappier's polynomial, stationary Gaussian Z^r-actions, edge covers, and lattice collisions, together with the two named published classical hypotheses `HostKraLocalCriterion` and `LeibmanNilsequenceConvergence`.
2. [BoxGowers/StatementDefs.lean](BoxGowers/StatementDefs.lean) — Minimal proof-independent helper definitions shared by `Challenge.lean` and `BoxGowers/Paper/Statements.lean`.
3. [BoxGowers/Witnesses.lean](BoxGowers/Witnesses.lean) — Concrete non-vacuous compiled witnesses and definition-agreement checks (`order5LoopOp` quasigroup/identity/non-associativity, `edgeCovers` on `Fin 2`, `iterSeqMulDiff_one`, `gowersNorm 1 2`, and `IsLTransverse`).
4. [Challenge.lean](Challenge.lean) — The 30 compared theorem statements (852 lines, importing only `BoxGowers.Defs` and `BoxGowers.StatementDefs`).
5. [BoxGowers/Paper/Statements.lean](BoxGowers/Paper/Statements.lean) — The proofs of all 30 compared statements matching `Challenge.lean`.
6. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT.md](AUDIT.md) — Exact mapping from paper results (version 1) to Lean declarations and axiom status.

## Proof modules (`BoxGowers/Proofs/`)

- `Lemma7_Gowers.lean` — Finite-interval Gowers nonnegativity, Gowers–Cauchy–Schwarz, triangle inequality, monotonicity, uniform bound, asymmetric and symmetric L1-stability, direct van der Corput (r = 1), and Host–Kra nilsequence criterion via diagonal extraction (r >= 2).
- `Remark8_Lacunary.lean` — Lacunary subsequence summability to a.e. vanishing, plus the maximal-ergodic Borel–Cantelli transfer lemma used across the L1-approximation steps (using Mathlib's maximal ergodic theorem directly, with no additional axioms).
- `Lemma10_EdgeCover.lean` and `Lemma11_Collision.lean` — Exact Gaussian edge-cover identity, delta^(|V|/2) bound, and cube-vertex separation count.
- `Theorem1_Box.lean` — Inductive Cauchy–Schwarz and padded-Jensen finite-scale box-seminorm bounds (Part (a)) and the free Z^(k-1)-Haar cocycle lift on `X × U(d)^{H_0}` (Part (b)).
- `Theorem2_Halfspace.lean` — Martingale-difference cube cancellation via the unique maximum vertex, quantitative N^(-2^(-(k-1))) decay (Part (a)), forward/backward L2 martingale convergence and pointwise tail reduction (Part (b)), and essential joint half-space tail reduction (Part (c)).
- `Lemma9_CRS.lean` and `Corollary3_Pinsker.lean` — Conditional entropy calculus, non-ergodic reverse-lexicographic entropy identity, half-space tail containment in the Pinsker factor, and joining-free Pinsker reduction for finitely generated abelian actions.
- `Theorem4a_QuasigroupCA.lean`, `Theorem4b_AlgebraicCore.lean`, and `Theorem4_ZeroEnt.lean` — Natural extension filtration builder, bipermutive quasigroup CA exactness and zero Z^2-entropy, order-5 non-associative loop non-isotopy, self-contained Noetherian adjugate Krull intersection, Pontryagin dual filtration with trivial tail, Ledrappier three-dot square convergence, and uniform-limit extension of Leibman's theorem.
- `Theorem5a_GaussianBoost.lean`, `RieszMeasure.lean`, `Theorem5b_RieszCore.lean`, and `Theorem5b_MixedGaussian.lean` — Edge-cover Gowers boosting for arbitrary alpha > 0, nilsequence frequency modulation, pure-point-spectrum convergence of atomic Gaussian factors via recursive L1-telescoping, explicit singular Riesz product construction, Szego/Gram–Schmidt and Kronecker determinant limits, Kolmogorov extension for stationary Gaussian Z^r-actions, Gaussian mutual-information zero-entropy proof, and full 1D half-space tails.
- `Theorem6a_Mixing.lean` and `Theorem6b_Sharpness.lean` — Quantitative 2^(s+k)-mixing criterion with polynomial-phase invariance of U^q, and the explicit fair Bernoulli product counterexample proving sharpness of l-transversality.

## External published inputs

Only two published classical results are taken as explicit named `Prop` hypotheses (zero custom `axiom` declarations):
- `HostKraLocalCriterion`: B. Host and B. Kra, *J. Anal. Math.* 108 (2009), Prop. 2.2, Def. 2.3, Cor. 2.14.
- `LeibmanNilsequenceConvergence`: A. Leibman, *Ergodic Theory Dynam. Systems* 25 (2005), Thm. A.

## Alternate proof notes

- For L1-approximation transfers in Theorems 2(b), 2(c), 5(a), 5(b), 6(a), and Corollary 3, the Lean proof uses Mathlib's maximal ergodic theorem together with Borel–Cantelli (`ae_eventually_birkhoff_le` in `Remark8_Lacunary.lean`) directly instead of full non-ergodic pointwise Birkhoff convergence; this proves the exact same almost-everywhere vanishing conclusions with zero extra axioms.
- For trigonometric polynomial L2-density in Step 4 of Theorem 5(a), the Lean proof uses periodic Stone–Weierstrass approximation on the torus `(R / 4R Z)^F`, giving the same uniform global bound and L2-density as Fejer means.

## Verification summary

All checks passed on this exact source tree under Lean 4.37.1 (`leanprover/lean4:v4.37.1`):
- `lake build BoxGowers Challenge`: clean build of all 24 Lean modules (0 errors, 0 warnings in `BoxGowers`).
- `lake env lean PrintAxioms.lean`: all 30 compared declarations use only Lean's three standard axioms.
- Standard Comparator (`lake --no-cache comparator`, Lean 4.37.1 default kernel + bundled nanoda 0.4.31): `Your solution is okay!`.
- Extended multi-kernel Comparator run (7 checker runs on the exported 74,993 declarations, including standalone nanoda 0.4.32 and bounded four-worker configurations): all seven checker runs passed (`Your solution is okay!`).

Copyright (C) Dave Goel 2026–now. All rights reserved.
