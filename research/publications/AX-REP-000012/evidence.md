# Reproduce: Finite reduction-to-box checks

The completed run passed its formula, anchor and reduction-in-box assertions and counted 2,095 Gamma-zero pairs in the tested box.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `gap_rb.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `f2c7f30a0dc28f4c1938cd225ca2c02f78ca4c9005f792eff2e9408be757a092`

Output SHA-256: `fd38b2020ba5e78603591c93c70b41badc7daaf5d823d393a8a21fe9adf740c7`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `0dc7c47906984de09d2f3c687ffa4323`. Recorded runtime: 1.31 seconds.
