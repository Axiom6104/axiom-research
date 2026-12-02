# AX-IC-0006 extended, conditional on Thurber (1973): 6^r for r ≤ 14, 10^r for r ≤ 8

## Claim
Assume (T3): for even n, wt(n) ≥ 9 ⇒ level(n) ≥ 4. Then the lower bounds L₃(r) for r ≤ 14 and L₅(r) for r ≤ 8 hold for all s ≥ 1, where L_p(r) means ‖2^s p^r‖₂ ≥ s + c·r, with c = 2 for p = 3 and c = 3 for p = 5. Together with the general upper bounds ‖6^r‖₂ ≤ 3r and ‖10^r‖₂ ≤ 4r (formally verified), this gives:
- ‖2^m 6^r‖₂ = m + 3r for 1 ≤ r ≤ 14 (previously r ≤ 12, unconditional and formal);
- ‖2^m 10^r‖₂ = m + 4r for 1 ≤ r ≤ 8 (previously r ≤ 7).

So, conditional on (T3), the least exponent where Zhang's Conjecture 2 fails lies in **[15, 16] for 6^r and [9, 10] for 10^r**. Previously the brackets were [13, 16] and [8, 10].

## Status of the assumption (T3)
(T3) follows from two results:
- **Thurber's theorem** (Pacific J. Math. 49 (1973) 229–242, read in full): ν(n) ≥ 9 ⇒ ℓ(n) ≥ λ(n) + 4.
- **ℓ(n) ≤ ‖n‖₂**, formally verified as `chainLen_le_C2`.

Note that M(n) = λ(n) whenever n is not a power of 2. Thurber's theorem is published but **not formalized here, and not independently re-checked**. These results are therefore conditional and computer-assisted, and are not formally verified.

## Method
`verification/check_ax_ic_0006_thurber.py` uses the same induction as Theorem A and as `check_ax_ic_0006_ext.py`. For each sum case with Λ > 0 it does the following:
- **Λ ∈ {1, 2, 3}:** a weight test with thresholds 3, 5, 9 (Cor. 2, Cor. 4, T3).
- **Λ ∈ {3, 4} with y ≡ 2 (mod 4):** the mod-4 sum split x = a + b, with b < 2^(Λ+1). This uses the same bound as `close3_s2` (`sum_yN`) and the same weight thresholds.
- **Small s:** checked exactly. Exact levels were needed 6 times; they come from the validated Python pruned table up to 2·2^24.
- **Where it stops:** the method stops at Λ = 5, at r = 15 (p = 3) and r = 9 (p = 5).

## Independent cross-check
An exact C++ table for even n ≤ 5·10⁸ was used to check every 2^s·3^r with r = 12, 13, 14 and every 2^s·5^r with r = 7, 8 in that range: 45 values.
- All satisfy the lower bound.
- All with s ≥ 2 equal s + cr exactly.
- The three with s = 1 (r = 13, 14 for p = 3; r = 7 for p = 5) exceed the bound by 1, which is allowed.
The table was deleted afterwards.

## Run details
- Command: `python verification/check_ax_ic_0006_thurber.py`
- Runtime and memory: 63.7 s, 279 MB peak RSS, 1 worker.
- Code: git commit 9389b2e plus this checker.
- Output:
```
p=3: L_p(r) verified for r <= 14; stop: (15, 2, 5, 'METHOD STOPS')
p=5: L_p(r) verified for r <= 8; stop: (9, 2, 5, 'METHOD STOPS')
usage counts: {'exact_levels': 6, 'T3_uses': 11}
```

## Formal verification (added the same day)
The result is now **formally verified, conditional on Thurber's theorem as an explicit hypothesis**.
- **Hypothesis:** `ThurberThm` (ν(n) ≥ 9 ⇒ ℓ(n) ≥ λ(n) + 4, Thurber's statement taken literally).
- **Theorems:** `C2_two_pow_mul_six_pow_eq_r14` and `C2_two_pow_mul_ten_pow_eq_r8`.
- **Bridge:** `thurberT3_of_thm` derives (T3) from the hypothesis via `chainLen_le_C2`.
- **New hand-written lemmas:** `close3` and `close4_s2` (ThurberTools.lean).
- **Generated files:** SpecificBoundsT.lean (30 lemmas) and SumCasesT.lean, produced by the `--t3` modes of the generators.
- **Audit:** `#print axioms` lists only [propext, Classical.choice, Quot.sound].
- **Memory:** the full build peaked at 2.34 GB RSS (mostly shared memory-mapped files).

## Caveats
- Thurber's theorem is assumed, not proved here.
- The Python checker and the Lean proof share the same mathematical strategy. They are therefore not independent derivations, although Lean checks every step.
