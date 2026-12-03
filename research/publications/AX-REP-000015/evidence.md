# Reproduce: Level-4 grouping feasibility through 36 leaves

The guarded level-4 run reported passing checks through a leaf budget of 36.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `level4_probe_v2.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `0e4427b82fa9034739334a63bf5006a813e2faff0dc33b945d15f8ef7090b04a`

Output SHA-256: `1e9fd06dcbd536f50a835380753d36d8f6eb996f90821f6693294c42a1bd97bb`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `a2b3e6276c7a451f9a72588f9222f7fa`. Recorded runtime: 23.05 seconds.

## Accompanying research drafts

- [`level4_feasibility.md`](manuscript-1.md)
- [`proof_level3.md`](proof-2.md)
- [`level3_lemmas.md`](manuscript-3.md)
- [`lemma_G_grouping.md`](manuscript-4.md)
