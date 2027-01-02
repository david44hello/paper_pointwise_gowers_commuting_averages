# Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/HLNLF.CCSRL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25839070  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25839069

## Abstract

We study pointwise almost everywhere convergence and Gowers uniformity of multiple ergodic averages A_N(w; f_1, …, f_k)(x) = N^(-1) ∑_(n=1)^N w_n ∏_(m=1)^k f_m(T_m^n x) for commuting invertible probability-preserving transformations T_1, …, T_k generating an abelian group G and bounded measurable functions f_1, …, f_k, without assuming base convergence, periodicity, or positive group entropy. First, we prove a universal finite-scale inequality bounding both ||A_N(w; f_1, …, f_k)||_(L^2) (uniformly over |w_n| ≤ 1) and the 2^(s+1)-th moments of the finite-interval Gowers norms ||g̃_x||_(U^(s+1)([1,N])) of g_x(n) = ∏_(m=1)^k f_m(T_m^n x) by an explicit finite-scale (s+k)-fold box-correlation average of a single slot f_l along T_l and T_l T_m^(-1) (m ≠ l). For k ≥ 3, these bounds extend unconditionally (up to factors d^(2^k) and d^(2^(s+k)), with no infinite-order assumption on T_i T_j^(-1)) to twists by a matrix entry of any measurable unitary cocycle along T_i T_j^(-1) with l ≠ i, j. Second, for any l-transverse homomorphism φ: G → ℤ (with φ(T_l) nonzero and distinct from φ(T_m) for m ≠ l) and G-covariant φ-filtration (F_m)_(m ∈ ℤ), bounded φ-martingale differences achieve O(N^(-2^(-(k-1)))) decay in squared L^2-norm and every 2^(s+1)-th Gowers moment; hence every f_l ∈ L^∞(F_∞) reduces almost everywhere to E[f_l | F_(-∞)] with vanishing of all U^(s+1)([1,N]) norms, simultaneous vanishing for all finite-step nilsequences, and pointwise vanishing for every fixed bounded weight w. A short elementary entropy argument places every finite-partition half-space tail inside the full-group Pinsker factor Π_G(X), yielding a joining-free ℤ^r-Pinsker reduction whenever T_l and T_l T_m^(-1) (m ≠ l) have infinite order. Third, inside zero G-entropy, half-space tails yield unconditional simultaneous-nilsequence reduction (and convergence for pairwise distinct nonzero exponents) on natural extensions of commuting exact endomorphisms (including an explicit zero-entropy nonlinear order-5 loop bipermutive cellular automaton) and, via Krull intersection and Pontryagin duality, single-slot reduction on irreducible principal algebraic ℤ^d-actions with an exposed unit-coefficient vertex and non-unit opposite face (yielding simultaneous-nilsequence convergence of the two-dimensional square (T_1, T_2, T_1 T_2) on Ledrappier's three-dot system, and T_1 T_2-slot reduction on arbitrary commuting extensions). Fourth, via an exact graph edge-cover identity for centered Gaussian exponentials paired with Gowers-norm monotonicity—a technique we call edge-cover Gowers boosting—we prove that for every stationary real Gaussian ℤ^r-action with spectral measure σ = σ_at + σ_dec and |σ̂_dec(w)| = O((log(2 + ||w||_∞))^(-α)) for any α > 0, every observation reduces pointwise simultaneously for all nilsequences to the atomic Gaussian factor (giving convergence for pairwise distinct nonzero directions), even for zero-ℤ^r-entropy singular Riesz-product Gaussian actions with 0 < α < 1/2 (whose finite-partition half-space tails are full for r = 1). Finally, we give a quantitative multiple-mixing criterion and show sharpness of l-transversality. The general unrestricted pointwise convergence problem for three or more commuting transformations remains open.

## Contents

- `paper/pointwise_gowers_commuting_averages_v1.pdf`: the paper (v1, 30 pages).
- `paper/pointwise_gowers_commuting_averages_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 16:05:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982484** (`2026-12-31 16:38:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
