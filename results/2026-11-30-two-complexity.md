# Computational record: 2-complexity, Zhang's Conjecture 2 (AX-IC-0004/0005/0006)

- **Date:** 2026-11-30.
- **Hardware:** Apple M1, 8 GB RAM, single thread.
- **Software:** clang 16 `-O2`, Python 3.15.2, numpy 2.5.5.
- **Code commit:** the commit containing this file. The engine was unchanged after its validation.

## Engine
`experiments/cpp/lcomplexity.cpp` computes ‖ℓt‖_ℓ for all t ≤ T. It uses the
recurrence plus exact pruning with lb(t) = min{k : ℓ^{k−1} ≥ t}, which is valid
because an expression with k copies of ℓ has value ≤ ℓ^k.

**Validation** (`tests/test_lcomplexity.py`; 17 tests pass):
- the reference implementation equals expression enumeration for ℓ = 2..7 (t ≤ 400);
- the pruned implementation equals the reference (t ≤ 3000);
- C++ equals Python (ℓ = 2, 3, 5, t ≤ 2·10⁵);
- Zhang's stated values ‖54‖₂ = 8 and ‖216‖₂ = 9;
- Zhang's Theorem 1 classification for every even n ≤ 2^17;
- Zhang's Prop 1 bounds.

**Cost:** ℓ = 2, T = 10⁸ (n ≤ 2·10⁸) takes 7.2 s and 201 MB.

## Results (exact output, abbreviated)
```
$ python experiments/python/zhang_conj2.py build/lcomplexity 100000000
||2^m 6^8||_2:  m=0..6  -> 24..30   (= m+24)
||2^m 6^9||_2:  m=0..4  -> 27..31   (= m+27)
||2^m 6^10||_2: m=0,1   -> 30,31
||2^m 10^5||_2: m=0..10 -> 20..30   (= m+20)
Conjecture 2 deviations within range: []
Question 4: checked 740 cases; deviations: []   [SUPERSEDED (session 4): Q4 is false for u = 2, 3, 4 at larger r, e.g. ||18^8||_2 <= 39 < 40; see AX-IC-0005]
```
```
$ (falsification of L_p(r) on the table, all 2^s p^r <= 2e8)
p=3: 217 (r,s) pairs; violations only at r=16, s=1,2   (||2*3^16||_2 = 32 < 33)
p=5: 145 pairs; violations only at r=10 (s=1..4), r=11 (s=2)
p=7: L_7 fails already at r=2 (||98||_2 = 8 < 9)
```
```
$ python verification/check_ax_ic_0004.py      -> L_3(r) for r<=9, L_5(r) for r<=5; fails at r=10 / r=6 (level-3 needed)
$ python -I verification/verify_certificates.py -> ALL CERTIFICATES VALID (6^16: 47 < 48; 10^10: 39 < 40)
$ python experiments/python/level_explore.py build/lcomplexity 100000000 3
even n <= 2e8 with level <= 3: 51463; distinct odd parts: 7664; odd-part weights 1..8
```
**Interpretation:**
- The table values for m beyond the computed range are **not** used for any claim.
- Theorem A's proof covers all m.
- Theorem B rests only on the certificates.
