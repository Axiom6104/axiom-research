# Reproduce: Exploratory level-5 2-complexity enumeration

A guarded level-5 enumeration reported completed checks through leaf budget 31.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `sl_check.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `869416b2444718ebf07e844e0efd4950eaa6369856df0a8a5df1a273573fdea0`

Output SHA-256: `1ec02b8389c8b06776c3bd155137a1744303625cbde1f61d8f19f8eb89d42613`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `9042501fe9f14965a1f873063a26a8fe`. Recorded runtime: 20.14 seconds.

## Accompanying research drafts

- [`lemma_SL_general.md`](manuscript-1.md)
