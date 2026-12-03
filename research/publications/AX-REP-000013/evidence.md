# Reproduce: Bounded regrouping tests of the level-3 obstruction

The completed run passed its internal assertions and reports weight maxima and residual split counts over its finite search.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `gap_f130.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `d88c3f68d0a040bd40dca6cb9f788af62d745c070e887cac2436290108d3e464`

Output SHA-256: `26559e4353b96e7b750d00c8fba3721df4bb91a4243db00893f2455694ef9553`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `de9c2b18a43b4225af0ea30849df1a0d`. Recorded runtime: 0.61 seconds.

## Accompanying research drafts

- [`proof_220_form2.md`](proof-1.md)
