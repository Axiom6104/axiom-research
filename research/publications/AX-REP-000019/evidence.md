# Reproduce: Exploratory level-4 2-complexity enumeration

A guarded level-4 enumeration reported completed checks through leaf budget 32.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `lemma_t_check.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `d3c37aa653fd2ca5ae3030284c620a0c774f7ebabe10f6b674db0970b55a05cf`

Output SHA-256: `a2e60c791228313a1aed16da5e28acfe571ca8e08614afacbaccf80aa03566d1`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `ff4890157f5441118d00f67bcce5415a`. Recorded runtime: 3.71 seconds.

## Accompanying research drafts

- [`lemma_T.md`](manuscript-1.md)
