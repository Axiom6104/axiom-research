# Established results (literature) and their dependencies

Source tags follow `literature/README.md`: [FT] means the full text was read; [ABS] means only the abstract was read; [SEC] means the result is known only from a secondary source.
"Ours" marks something reproduced or checked in this repository.

| ID | Statement | Source | Our status |
|---|---|---|---|
| ER-1 | C(n) obeys the recurrence over additive and multiplicative splits | folklore / Guy | Informal proof: `proofs/informal/recurrence.md` |
| ER-2 | C(n) ≥ 3 log₃ n (Selfridge); equivalently, E(k) has the closed form 3^m, 4·3^(m−1), 2·3^m | Mahler–Popken / Selfridge (attribution per Altman 2018 [FT]); Guy 1986 [SEC] | **Proved (PO-1) and formally verified in Lean** (`proofs/lean/AxiomIC/MaxValue.lean`) |
| ER-3 | C(n) ≤ 3 log₂ n for n > 1 (binary/Horner construction) | Guy [SEC] | — |
| ER-4 | C(n) ≤ (41/ln 55296) ln n ≈ 4.125 log₃ n for all n > 1 | Zelinsky 2022 [ABS] | — |
| ER-5 | C(n) ≤ 3.620 log₃ n for almost all n | Cordwell et al. (via He) [SEC] | — |
| ER-6 | Classification of {n : δ(n) < 1} | Altman–Zelinsky Thm 1.6 [FT] | **Reproduced exactly for n ≤ 10⁸** (368 numbers) |
| ER-7 | Classification of {n : δ(n) < 12δ(2)} | Altman–Zelinsky Thm 5.1 [FT, families not yet transcribed] | — |
| ER-8 | C(2^a 3^k) = 2a + 3k for a ≤ 21 | Altman–Zelinsky Thm 1.7 [FT] | Consistent with our table for 2^a 3^k ≤ 10⁸ |
| ER-9 | C(2^a 3^k) = 2a + 3k for a ≤ 48 | Altman 2018 Thm 1.6 [FT]: computer-assisted proof (Algorithm 10; about 20 h; cost doubles per step in a) | — |
| ER-10 | No counterexample to C(2^i) = 2i for 2^i ≤ 2^126, nor to C(2^i 3^j 5^k) = 2i+3j+5k (k ≤ 5) for values ≤ 10^36 | He 2023 App. A.1 [FT] | Computational evidence only |
| ER-11 | The defect set is well-ordered with order type ω^ω | Altman 2013 [SEC] | — |
| ER-12 | Defect self-similarity; stability results for b(a·3^k+1)3^ℓ | Altman–Arias de Reyna [ABS] | — |
| ER-13 | All C(n) for n ≤ N can be computed in O(N polylog N) time; a single C(n) in O(n^0.6154) | He 2023 [ABS+FT] | — |
| ER-14 | Guy's question "C(p) = C(p−1) + 1 for primes p" is false; least counterexample is 353942783 | Fuller 2008, via OEIS [SEC] | Checkable with our engine (needs N ≈ 3.6·10⁸, ≈ 360 MB) |
| ER-16 | 2-complexity: log₂ n ≤ ‖n‖₂ ≤ 2 log₂ n − 1; classification of level 1 and level 2 (Thm 1); ‖2^m6^r‖₂ = m+3r (r ≤ 7) and ‖2^m10^r‖₂ = m+4r (r ≤ 4) (Thm 2) | Zhang 2024 [FT, statements] | Thm 1 reproduced for n ≤ 2^17; Thm 2 extended (AX-IC-0004); Conj. 2 disproved (AX-IC-0005) |
| ER-15 | #{n ≤ x : δ(n) < r} = Θ_r((log x)^{⌊r⌋+1}) | Altman–Zelinsky [ABS] | — |

## Dependency map (what our code and claims rely on)
- `complexity_reference` depends on ER-1.
- `complexity_pruned` and `complexity.cpp` depend on ER-1 and ER-2. Both are now proved; ER-2 is also formalized in Lean.
- AX-IC-0004 depends on ER-16 (Zhang Thm 1) through the implication "level ≤ 2 ⇒ binary weight ≤ 4".
- `verify_defect_below_one.py` treats ER-6 as an independent oracle.
