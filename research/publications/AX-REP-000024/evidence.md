# Reproduce: Residual product cases through 60 leaves

In completed boxes through 14 factors, all 73 core tuples passed the singleton reduction. The separate 60-leaf run identified 7,020 crossing pairs where the regrouping test failed on the stored factorization.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `dcr_core.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `cad05b639dc5791787d42c0fb8f8a95651849852dc9126d4710269e06a319c2f`

Output SHA-256: `02980229170e40b36412a42e27b63e408475107969ad7dde8d8825d025e51b4e`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `924c23d4c984484ba15835a7934003d8`. Recorded runtime: 16.34 seconds.
