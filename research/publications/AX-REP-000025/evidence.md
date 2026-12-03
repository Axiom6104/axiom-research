# Reproduce: Finite test of the H-AF half-bound

In completed boxes for two through nine factors, the run found 18 tuples for which every singleton reduction failed. None violated the H-AF half-bound; the tight example was 9,375.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `dcr_a4.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `a520803b2d87c93e48607cbbcef1d85298bca75d3f374244ff7cbd3641cb9d38`

Output SHA-256: `3e36b21af8a79473210621a574b9e7ca6bc23a34eecc9ee7214ab120f5a52f88`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `5f27c3594fe84a2889d3dc64d0161091`. Recorded runtime: 1.01 seconds.

## Accompanying research drafts

- [`gamma_af.md`](manuscript-1.md)
- [`gamma_mincex.md`](manuscript-2.md)
