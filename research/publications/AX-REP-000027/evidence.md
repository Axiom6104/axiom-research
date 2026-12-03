# Reproduce: Guarded finite checks of the Gamma-bound and H-AF

The run found no violations in its completed ranges: the factor-count search through nine factors and the formal-level search through level six, under the program's reduction and correctness assumptions.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `gamma_pg.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `8a94fa2e97be6c556b6179753dc84b9b93e863c703811c304b6c0d429d2e33af`

Output SHA-256: `6d18f9a393114fead8f0192185dc17d57ca6d310aadbfd6dde0343a0f7d888d3`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `bb3ff5de55104c4a91b66a94a20f1b21`. Recorded runtime: 0.30 seconds.

## Accompanying research drafts

- [`dcr_b3_receipt.md`](manuscript-1.md)
