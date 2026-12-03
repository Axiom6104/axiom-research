# Reproduce: Gamma-bound box checks through nine factors

The run completed the guarded factor-count boxes from one through nine, with no identity failures in those checks.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `dc4_gamma.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `586929fc9a2a4be16eed3bba81952aca96174dc1901f98d7fac04709d7582a5f`

Output SHA-256: `5118bb9794b977c48bca16c6255714bc08a28bf2a6170fce80d89a9aeceae185`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `1a2070ed0aae48a39fbe523803014cb4`. Recorded runtime: 2.21 seconds.

## Accompanying research drafts

- [`dc4_gamma.md`](manuscript-1.md)
