# Reproduce: Finite adaptive-policy certificate checks for mixed integer complexity

The run reported passing exact certificate checks at 3,456, 20,736, and 62,208 states. The strongest reported certificate coefficient was 1.354047 at 62,208 states. This experiment supplies finite evidence only; it does not establish an almost-all mathematical upper bound.

Exploratory finite evidence only. Any accompanying informal proofs, Lean drafts, or conjectures remain unverified.

Original script: `upper_rate/borrow_mdp.py`. The published copy is byte-for-byte identical.

```sh
python3.12 -I experiment.py > reproduced.txt
```

Use the default arguments on Linux and the Python standard library. Compare completed ranges, check markers, counts and witnesses with `experiment-output.txt`. Elapsed times and hardware-dependent stopping points may vary. A shorter run does not reproduce the recorded scope.

Script SHA-256: `52650217ad144c043d3463b890dacad9b9abc96b8f51d0441a632aac2b997d69`

Output SHA-256: `c5e73dcc6dd46d64263d2c7974844c2cb678cbe5466a5066d6942d5e30aa022c`

Pinned research revision: `932c099e2d19e62886b2c131ab0f35e11f577da8`

Passing exploratory receipt: `afb9069696804dddacab2d2873f3addf`. Recorded runtime: 61.12 seconds.
