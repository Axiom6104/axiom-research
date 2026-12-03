# Reproduce: Exploratory level-4 2-complexity enumeration

A guarded level-4 enumeration reported completed checks through leaf budget 36.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `d_class_check.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `ab8c4741363b485abe26c22d3ebdf69552c5462d8fa3db46efa18813bdbbd5fd`

Output SHA-256: `6b0738a3936e33f1f4d17abb239ebaa3d18358131167c1d78bd111b6235adfb0`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `380d8dc4ef4143f7989e4a3f4b01868f`. Recorded runtime: 10.82 seconds.

## Accompanying research drafts

- [`lemma_D.md`](manuscript-1.md)
