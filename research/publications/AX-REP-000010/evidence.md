# Reproduce: Finite saturation checks for level-3 factor shapes

The completed bounded saturation run passed its exactness assertions, including P1 and R2, and reports per-box P2 and P3 counts.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `gap_sat2.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `a5b25607263f032a4f6c5c027a888d80dca368f79eaceff297654a8f8e845f42`

Output SHA-256: `c67efbf431359ef888308b96938a670b23764f74df19518664a66fd3388eb3eb`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `8a1efc06ce304e86abe79fed1ea71184`. Recorded runtime: 0.91 seconds.
