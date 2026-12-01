# Computational record: session 4 (2026-11-30)

**Hardware:** Apple M1, 8 GB RAM, single thread.

## 1. Bounded search for an earlier failure of Zhang's Conjecture 2 (AX-IC-0006)
- **Command:** `experiments/python/ub_first_failure.py TABLE_1e9.bin 3 3 16`.
  - MMAX = 3, depth 3, y ≤ 16.
  - TABLE_1e9 was regenerated with `build/lcomplexity 2 1000000000` (2 min, 1 GB).
- **Targets:** 2^m·6^r for r = 10..15 and 2^m·10^r for r = 6..9, with m = 0..3.
- **Result:** for every target, the (exact or heuristic) upper bound **equals** the conjectured value m+3r or m+4r. No saving was found.
- **Cost:** 1.0 s; 0.12 GB RSS (0.06 GB private footprint).
- **Interpretation:** weak evidence only. Targets beyond the exact table (n > 2·10⁹) are checked only by the heuristic search, so failures at larger m or with more elaborate expressions are not excluded. The proved bracket is unchanged: [10, 16] for 6^r, [6, 10] for 10^r.

## 2. Hypothesis checks and memory measurements of the Lean development
See `proofs/lean/PACKAGE.md`, which lists RSS and private footprint per step.

## 3. A first attempt that failed
The first launch of the §1 search failed at import (FA-5: wrong repository-root path). The script was fixed and re-run as above. The session-3 reproduction script `ub_experiments.py` had the same bug and is re-run in §4.

## 4. Re-running the session-3 heuristic search from the repository
- **Command:** `experiments/python/ub_experiments.py TABLE_1e9.bin` (after the FA-5 fix).
- **Outcome:** every row is **identical** to the session-3 run (best: ‖2·3^48‖₂ ≤ 92, ‖2·5^30‖₂ ≤ 85).
- **Cost:** 348 s; 0.80 GB RSS; 0.23 GB private footprint.
- **Verdict:** the reproduction script is now verified.
