# Computational record: 2-complexity to 2·10⁹ and the heuristic upper-bound search

**Date:** 2026-11-30.
**Hardware:** Apple M1, 8 GB, single thread.

## 1. Exact table, even n ≤ 2·10⁹
- **Command:** `build/lcomplexity 2 1000000000 TABLE_1e9.bin`.
  - Memory-reduced engine: no lb table when ℓ = 2.
  - Its output is byte-identical to the previous engine at T = 10⁸, and for ℓ = 3 at T = 2·10⁵.
- **Cost:** 124 s, 1.0 GB peak, 1.17·10¹¹ additive checks.
- **Output:** max ‖n‖₂ = 44. The table (1 GB) is not committed; regenerate it with the command above.

## 2. Stable values (exact, from the table)
`min_s (‖2^s p^r‖₂ − s)` over all 2^s p^r ≤ 2·10⁹, compared with the "conjectural" c·r (c = ‖2p‖₂ − 1):
- **p = 3:** equal to 2r for r ≤ 15. Deficit of 1 at r = 16, 17, 18.
- **p = 5:** equal to 3r for r ≤ 9. Deficit of 1 at r = 10, 11, 12.
- **p = 7, 11, 13:** deficits from r = 2, 2 and 4 respectively.

Moreover ‖2^s p^r‖₂ = s + cr exactly whenever s ≥ r, for all p ∈ {3, 5} cases in range below the deficits. For s < r the value can exceed s + cr; for example ‖2·3³‖₂ = 8.

## 3. Validation of the Lean hypotheses
- **Command:** `verification/check_zhang_hypotheses.py TABLE_1e9.bin`.
- **Result:** ZhangCor2 has 999,999,535 instances and 0 violations; ZhangCor4 has 999,968,071 instances and 0 violations.
- **Cost:** 43 s. The first run used 2.5 GB RSS (memmap plus 50M-element chunks), which is **over budget**. The chunk size is now 10M.

## 4. Heuristic upper-bound search
- **Command:** `experiments/python/ub_experiments.py TABLE_1e9.bin`.
- **Configuration:** `UBSearch(ymax=16, depth=2)`.
- **Cost:** 341 s, 0.88 GB peak.

| target | bound on ‖2p^r‖₂ | conj. 1+cr | implied ‖(2p)^r‖₂ ≤ | ratio |
|---|---|---|---|---|
| 2·3^19 | 39 | 39 | 57 | 3.0000 |
| 2·3^20 | 40 | 41 | 59 | 2.9500 |
| 2·3^24 | 48 | 49 | 71 | 2.9583 |
| 2·3^32 | 62 | 65 | 93 | 2.9062 |
| 2·3^40 | 77 | 81 | 116 | 2.9000 |
| **2·3^48** | **92** | 97 | **139** | **2.8958** |
| 2·3^64 | 123 | 129 | 186 | 2.9062 (search budget limited) |
| 2·5^13 | 40 | 40 | 52 | 4.0000 |
| 2·5^14 | 43 | 43 | 56 | 4.0000 |
| 2·5^15 | 45 | 46 | 59 | 3.9333 |
| 2·5^20 | 59 | 61 | 78 | 3.9000 |
| **2·5^30** | **85** | 91 | **114** | **3.8000** |
| 2·5^40 | 114 | 121 | 153 | 3.8250 (search budget limited) |

**Certified bounds:** the bold rows are certified by explicit expressions (`results/AX-IC-0005-certificates.json`), checked by the independent evaluator and in Lean (`AxiomIC/Two/Asymptotic.lean`). They give

  lim ‖6^r‖₂ / r ≤ 139/48 ≈ 2.8958   and   lim ‖10^r‖₂ / r ≤ 19/5 = 3.8.

The search is heuristic; the bounds are certainly not optimal.


## Update 2026-12-01: deeper search (depth 3)
- **Setup:** `UBSearch(ymax=16, depth=3)` on the regenerated exact table (n ≤ 2·10⁹), single thread.
- **Probe output:**
```
p=3 r=48 depth=3: ||2p^r|| <= 91 (conj 97); ||(2p)^r|| <= 138; ratio 2.8750; 304.6s
p=3 r=56 depth=3: ||2p^r|| <= 110 (conj 113); ||(2p)^r|| <= 165; ratio 2.9464; 474.9s
```
- **Resources:** peak RSS 1.73 GB, of which about 1 GB is the memory-mapped table.
- **Certificate:** the 91-two expression for 2·3^48 was extracted and added to `results/AX-IC-0005-certificates.json` as "2*3^48 (depth 3)".
  - The independent evaluator passes.
  - It is checked by Lean `decide` (`cert3_48b_spec`).
- **Consequence:** **lim ‖6^r‖₂/r ≤ 23/8 = 2.875** (formal: `lim_six_23_8`), improving 139/48 ≈ 2.8958.
- **Caveat:** the search remains heuristic, and the bound is not claimed to be optimal.
- **Depth 3 for p = 5 (2026-12-01):** no improvement on 19/5.
```
p=5 r=30 depth=3: ||2p^r|| <= 85 (conj 91); ||(2p)^r|| <= 114; ratio 3.8000; 88.4s
p=5 r=24 depth=3: ||2p^r|| <= 69 (conj 73); ||(2p)^r|| <= 92; ratio 3.8333; 6.4s
p=5 r=36 depth=3: ||2p^r|| <= 103 (conj 109); ||(2p)^r|| <= 138; ratio 3.8333; 586.6s
```
  - Peak RSS 1.91 GB, including the memory-mapped table.
- **Depth 3 for 2·3^72 (2026-12-01):** stopped after 80 min without a result, at 1.05 GB RSS, under the time box. Inconclusive. A larger budget, or a search that exploits the cyclotomic structure directly, would be needed.
- **ymax = 4 at depths 4 and 5 for 2·3^48 (2026-12-01):** both give 91 (146 s and 452 s). There is no further gain in this search family, so 91 looks locally robust.
