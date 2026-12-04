# Reproduce: Finite census of Gamma-tight Fermat products

The completed census covered factor counts 1 through 10 in the stated boxes. The run reported no Gamma or TEL1 violations and one HER diagnostic witness at factor count 6.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `tight_census.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `f9aabe3eb15b20df1957b44accbc589cc0ee1aadc35f0f290ecdb8b98e8262a0`

Output SHA-256: `f835d365c3e3289fed1ee742eaaa2dee001638d4df6353ef3e29967d7a404e8d`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `a24c9213e5c6418fba57d5aa2c5d038d`. Recorded runtime: 1.57 seconds.
