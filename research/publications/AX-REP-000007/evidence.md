# Reproduce: Level-3 flattening checks through 52 leaves

The run reported passing exactness and flattening checks through a leaf budget of 52.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `level3_flat.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `492ca322b32b9a9a1e3d26c5bb674ea4cc49da43cbc257e15a10b838041364be`

Output SHA-256: `3014bd9aaa0abe3b0617ebbd3f5f8dccdb91edf40707c360e3826ddf11c8c7af`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `524c9aa6c03a459294359b3c40e53394`. Recorded runtime: 9.02 seconds.
