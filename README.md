# Finite-Scale Box Seminorms Control Gowers Uniformity for Commuting Maps

Dave Goel · [Version 1 of the paper](https://doi.org/10.5281/zenodo.25839070)

This snapshot contains the minimal Lean 4.37.1 formalization comparing all 24 main theorem declarations covering Theorems 1, 2, 4, 5, 6 and Corollary 3 of version 1 of the paper (11 unconditional and 13 conditional on two published classical theorems stated as explicit `Prop` hypotheses, with zero custom Lean axioms). Supporting Lemmas 7, 9, 10, 11 and Remark 8 are proved unconditionally (or conditional on Host–Kra 2009 for Lemma 7(c), $r \ge 2$) in the `BoxGowers` proof library and kept outside `RegistryChallenge.lean`. See [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for the exact scope, hypotheses, and proof walkthrough.

## Checking the proofs

```bash
cd lean
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under [CC-BY-NC-SA-4.0](LICENSE).
