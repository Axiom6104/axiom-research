# Reproduce: Minimal-factorization regrouping test

The run processed 7,020 residual pairs through a 60-leaf range and found no successful regrouping. It recorded 3,630 failures and 3,390 capped cases; the capped cases remain unresolved by this test.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `dcr_b3.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `c3bf8cbeb5cb0f8b6e560266fb78ec658a7c949cf1ffdbdb3763738c2623b5f4`

Output SHA-256: `47731ff327d981f1699dad90d9042007e18d971bfa6fae09b7bf76c5074041f7`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `c248611da27a43558f64ba6cf5544bac`. Recorded runtime: 18.74 seconds.
