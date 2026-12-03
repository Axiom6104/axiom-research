# Reproduce: Level-3 enumeration and bounded product regrouping

The guarded run reported 1,141,708 values through 60 leaves and no binary-weight violation at level 3. In separate completed boxes through 12 factors, subsets of size one or two sufficed for the tested regrouping reduction.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `dcr_hrg.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `1fabf0fa43420e725175b32cfa251ae9417f44bd5b429908220f488123448f75`

Output SHA-256: `74d753f5b6fa25a3124cb1f00d72897d43f26d3ab21a0b92e97e7eae02ac2c12`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `e4f6ce64f21a4cfcb815ba7e5ae3c6fd`. Recorded runtime: 10.42 seconds.
