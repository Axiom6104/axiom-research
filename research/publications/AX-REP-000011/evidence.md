# Reproduce: Finite level-3 factor-shape conflict search

The completed run checked R2 and counted conflicts among the tested coarse and labeled factor shapes.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `gap_type3.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `49cd5a991285f482706e6a214617f3b3502f2ad3b61c8b5caa37bff9fc8f6c5c`

Output SHA-256: `f37140e11f8ed74523e41f72a7882d2275d44c1a568ec698f078b6decd709b20`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `7a9374fc0dc34730960c762e2d7aed8d`. Recorded runtime: 14.73 seconds.
