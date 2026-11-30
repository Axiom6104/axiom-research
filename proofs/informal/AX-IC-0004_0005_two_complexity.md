# 2-complexity of 2^m·6^r and 2^m·10^r: the open cases of Zhang's Theorem 2, and a disproof of Zhang's Conjecture 2

**Date:** 2026-11-30.

**Status (updated 2026-11-30, session 3):**
- **Lean:** AX-IC-0004 is formally verified *conditional only on Zhang's Cor 4*; Cor 2 was re-proved formally. AX-IC-0005 is formally verified unconditionally. The asymptotic bounds were improved to 139/48 and 19/5. See `proofs/lean/README.md`.
- The manuscript version is `papers/2complexity/main.tex`.

**Original status (session 2):**
- **AX-IC-0004** (lower bounds): informally proved, pending review. The proof depends on Zhang's Theorem 1 (a published result). Every finite case is machine-checked by `verification/check_ax_ic_0004.py`. **Self-reviewed only.**
- **AX-IC-0005** (disproof): **rigorous by explicit certificate.** The expressions are checked by `verification/verify_certificates.py`, which imports nothing from this repository. Self-reviewed only.

**Originality:** see §5. These results do not appear in the sources reviewed.

## 1. Setting

**Source:** P. Zhang, *The 2-complexity of even positive integers*, INTEGERS 24 (2024) A109, arXiv:2411.19364. Statements were read from the arXiv v1 HTML on 2026-11-30.

**Definitions.**
- For even n ≥ 2, ‖n‖₂ is the least number of 2's in an expression for n built with +, × and parentheses.
- Equivalently: ‖2‖₂ = 1, and for other n, ‖n‖₂ = min ‖a‖₂ + ‖b‖₂ over even a, b ≥ 2 with a + b = n or ab = n. The proof of this is the same as `recurrence.md`; every subexpression value is even and at least 2.
- M(n) := ⌈log₂ n⌉ − 1, so 2^M < n ≤ 2^{M+1}.
- level(n) := ‖n‖₂ − M(n).
- w(n) := the binary weight of n (the number of 1-bits).

**Facts used.**
- **(F1)** Zhang Lemma 3(3) / Prop 1: ‖n‖₂ ≥ log₂ n.
  - *Proof:* an expression with k twos has value ≤ 2^k, by induction. The leaf is 2. For x, y ≥ 2, x + y ≤ xy. Products multiply.
  - *Consequence:* level(n) ≥ 1, since n > 2^M.
- **(F2)** ‖2^a‖₂ = a, for a ≥ 1. *Proof:* (F1) gives ≥, and 2·2·…·2 gives ≤.
- **(F3)** Submultiplicativity: ‖ab‖₂ ≤ ‖a‖₂ + ‖b‖₂. In particular ‖2z‖₂ ≤ ‖z‖₂ + 1.
- **(F4)** Zhang Theorem 1 (Prop 3 and Prop 4).
  - level(n) = 1 iff n = 2^M + 2^t with 1 ≤ t ≤ M. Hence level(n) = 1 implies w(n) ≤ 2.
  - For M ≥ 3, level(n) = 2 iff n has one of the forms (a)–(d). Every such form is a sum of at most 4 powers of 2, so level(n) = 2 implies w(n) ≤ 4. Carries can only lower the weight.
  - **This is the only external dependency.** Our test suite independently confirms Theorem 1 for every even n ≤ 2^17 (`tests/test_lcomplexity.py`). That is not a proof.
- **(F5)** Top-level split. If e is an optimal expression for n, then e = e₁ ∘ e₂ with ‖n‖₂ = ‖v₁‖₂ + ‖v₂‖₂, where vᵢ = val(eᵢ). This holds because ones(eᵢ) ≥ ‖vᵢ‖₂, and replacing each eᵢ by an optimal expression cannot increase the count.

## 2. Theorem A (AX-IC-0004)

Let p be an odd prime, c := ‖2p‖₂ − 1 and r ≥ 1. Define

  **L_p(r):** ‖2^s p^r‖₂ ≥ s + c·r for every integer s ≥ 1.

Then **L₃(r) holds for 1 ≤ r ≤ 9** (c = 2, since ‖6‖₂ = 3), and **L₅(r) holds for 1 ≤ r ≤ 5** (c = 3, since ‖10‖₂ = 4).

**Corollary A.** For every m ≥ 0:
- ‖2^m·6^r‖₂ = m + 3r for 1 ≤ r ≤ 9;
- ‖2^m·10^r‖₂ = m + 4r for 1 ≤ r ≤ 5.

This determines the three values Zhang left open: r = 8, 9 for 6^r, where Zhang proved only m+3r−1 ≤ · ≤ m+3r, and r = 5 for 10^r, where Zhang proved m+19 ≤ · ≤ m+20. The cases r ≤ 7 and r ≤ 4 are Zhang's Theorem 2, re-proved here.

*Proof of the corollary from Theorem A.*
- **Lower bound:** 2^m·6^r = 2^{m+r}·3^r with s = m + r ≥ 1, so L₃(r) gives ‖·‖₂ ≥ m + r + 2r = m + 3r. Similarly 2^m·10^r = 2^{m+r}·5^r gives ≥ m + r + 3r.
- **Upper bound:** 6 = 2 + 2·2 uses 3 twos and 10 = 2 + 2·(2+2) uses 4, so by (F3) and (F2), ‖2^m·6^r‖₂ ≤ m + 3r and ‖2^m·10^r‖₂ ≤ m + 4r. ∎

### Proof of Theorem A

We use induction on r. Fix r, and assume L_p(i) for all 1 ≤ i < r. Suppose L_p(r) fails, and let s ≥ 1 be **minimal** with ‖n‖₂ ≤ s + cr − 1, where n := 2^s p^r. By (F5), take an optimal top-level split n = x ∘ y.

**Case ×.** Here n = xy with x and y even and ‖n‖₂ = ‖x‖₂ + ‖y‖₂. Since p is prime, x = 2^a p^i and y = 2^b p^{r−i} with a, b ≥ 1, a + b = s and 0 ≤ i ≤ r.
- *If 1 ≤ i ≤ r−1:* by the induction hypothesis, ‖x‖₂ ≥ a + ci and ‖y‖₂ ≥ b + c(r−i). So ‖n‖₂ ≥ s + cr, a contradiction.
- *If i = 0 (or symmetrically i = r):* x = 2^a, so ‖x‖₂ = a by (F2). Then y = 2^{s−a}p^r with s − a = b ≥ 1, and ‖y‖₂ = ‖n‖₂ − a ≤ (s−a) + cr − 1. This contradicts the minimality of s.

**Case +.** Here n = x + y with x ≥ y ≥ 2 both even and ‖n‖₂ = ‖x‖₂ + ‖y‖₂.
- By (F1), log₂ x + log₂ y ≤ ‖n‖₂ ≤ s + cr − 1, so xy ≤ 2^{s+cr−1}. Since x ≥ n/2 = 2^{s−1}p^r, this gives **y ≤ 2^{cr}/p^r**.
- Let K := ⌊log₂ p^r⌋. Whenever 2(p^r − 2^K) > y, which is checked for every case below, we have 2^{s+K} < x ≤ 2^{s+K+1}, so M(x) = s + K for every s ≥ 1. Therefore

  level(x) = ‖x‖₂ − M(x) ≤ (s + cr − 1 − ‖y‖₂) − (s + K) = **cr − 1 − ‖y‖₂ − K =: Lb(y)**,

  which does not depend on s.
- If Lb(y) ≤ 0, this contradicts level ≥ 1 (F1).
- If Lb(y) = 1 or 2, (F4) gives w(x) ≤ 2 or ≤ 4 respectively. We exclude this by bounding w(x) below for every s ≥ 1. Write y = 2^j u with u odd. For s ≥ j + t₀, where 2^{t₀} ≥ u,

  x = 2^j (2^t p^r − u) = 2^j (2^t (p^r − 1) + (2^t − u)),  with t = s − j and 0 ≤ 2^t − u < 2^t.

  The two parts occupy disjoint bit ranges, so w(x) ≥ w(p^r − 1). The finitely many s < j + t₀ are computed directly.

The case table, computed exactly by `verification/check_ax_ic_0004.py`, is:

| p | r | y_max = ⌊2^{cr}/p^r⌋ | cases y : Lb(y) [min w(x) over s ≥ 1, needed] |
|---|---|---|---|
| 3 | 1, 2 | 1 | no sum case |
| 3 | 3, 4 | 2–3 | 2: 0 |
| 3 | 5, 6 | 4–5 | 2: 1 [5 ≥ 3]; 4: 0 |
| 3 | 7 | 7 | 2: 1 [4 ≥ 3]; 4: 0; 6: −1 |
| 3 | 8 | 9 | 2: 2 [5 ≥ 5]; 4: 1 [5 ≥ 3]; 6: 0; 8: 0 |
| 3 | 9 | 13 | 2: 2 [7 ≥ 5]; 4: 1 [7 ≥ 3]; 6: 0; 8: 0; 10: −1; 12: −1 |
| 5 | 1 | 1 | no sum case |
| 5 | 2 | 2 | 2: 0 |
| 5 | 3 | 4 | 2: 1 [5 ≥ 3]; 4: 0 |
| 5 | 4 | 6 | 2: 1 [4 ≥ 3]; 4: 0; 6: −1 |
| 5 | 5 | 10 | 2: 2 [5 ≥ 5]; 4: 1 [5 ≥ 3]; 6: 0; 8: 0; 10: −1 |

The values ‖y‖₂ for y ≤ 14 are 1, 2, 3, 3, 4, 4, 5 (for y = 2, 4, …, 14). They are computed by the validated reference implementation, and each is easy to check by hand from (F1) together with an explicit expression.

Every case closes, which proves Theorem A. ∎

**Where the method stops.** For p = 3, r = 10 (and p = 5, r = 6), the case y = 2 gives Lb = 3. Closing it would need a classification of level 3, which Zhang does not provide. Our data show that level 3 contains numbers of binary weight up to 8 (`experiments/python/level_explore.py`), while w(3^10 − 1) = 8. So even a hypothetical bound "level 3 ⇒ w ≤ 8" would not be enough.

## 3. Theorem B (AX-IC-0005): Zhang's Conjecture 2 is false

Zhang's Conjecture 2: for m ≥ 0 and r ≥ 1, ‖2^m 6^r‖₂ = m + 3r and ‖2^m 10^r‖₂ = m + 4r. Zhang himself warned it "may well be entirely wrong for large r".

**Theorem B.** For every m ≥ 0:
- ‖2^m·6^r‖₂ ≤ m + 3r − 1 for every r ≥ 16;
- ‖2^m·10^r‖₂ ≤ m + 4r − 1 for every r ≥ 10.

Consequently both parts of Conjecture 2 fail for all large r. Moreover

  lim_{r→∞} ‖6^r‖₂ / r ≤ 47/16 = 2.9375 < 3,  and  lim_{r→∞} ‖10^r‖₂ / r ≤ 39/10 < 4.

The limits exist by Fekete's lemma, since r ↦ ‖6^r‖₂ is subadditive by (F3).

*Proof.*
1. `results/AX-IC-0005-certificates.json` contains explicit expressions using only 2, + and ×:
   - 6^16 with 47 twos;
   - 10^10 with 39 twos;
   - the underlying 2·3^16 with 32 twos and 2^4·5^10 with 33 twos.

   `verification/verify_certificates.py` parses and evaluates them with exact integers and counts the twos. Hence ‖6^16‖₂ ≤ 47 and ‖10^10‖₂ ≤ 39.
2. For r ≥ 16, (F3) gives ‖6^r‖₂ ≤ ‖6^16‖₂ + (r−16)·‖6‖₂ ≤ 47 + 3(r−16) = 3r − 1. Applying (F3) again gives ‖2^m 6^r‖₂ ≤ m + 3r − 1.
3. The same argument for 10 gives 39 + 4(r−10) = 4r − 1.
4. The limit bounds follow from ‖6^{16k}‖₂ ≤ 47k and ‖10^{10k}‖₂ ≤ 39k. ∎

**Mechanism.** The certificate is

  2·3^16 = 2 + 2·(3^16 − 1),  where 3^16 − 1 = (3−1)(3+1)(3²+1)(3⁴+1)(3⁸+1) = 2·4·10·82·6562.

Each factor 3^{2^i} + 1 = 2 + (3^{2^i} − 1) is again cheap, recursively. A single "+2" therefore buys a long product of cheap cyclotomic factors. The 10^10 certificate uses 2·5^10 = 2 + 2(5^10 − 1) in the same way, with 5^10 − 1 = (5^5−1)(5^5+1). This plausibly explains why exponents with many small cyclotomic factors (r = 16 = 2^4, r = 10) are where savings first appear.

## 4. What remains open (precisely)

- **6^r with 10 ≤ r ≤ 15:**
  - *Is ‖2^m 6^r‖₂ = m + 3r for all m?*
  - *Evidence:* our exact table shows no saving for 2^s·3^r ≤ 2·10^8, so s is small.
  - *What is needed:* either a level-3 classification (for the lower bound) or a better construction (for the upper bound).
- **10^r with 6 ≤ r ≤ 9:** the same question.
- **Exact limits:** the values of lim ‖6^r‖₂/r and lim ‖10^r‖₂/r.

## 5. Adversarial self-review

1. **Is the definition the same as Zhang's?**
   - Zhang defines ‖·‖_l on lℤ⁺ by the recurrence over sums and products of multiples of l. Ours is the same.
   - Our engine reproduces Zhang's stated values ‖54‖₂ = 8 and ‖216‖₂ = 9, and his full Theorem 1 classification for n ≤ 2^17.
2. **Is the dependency on Zhang Thm 1 used correctly?**
   - We use only "level ≤ 2 ⇒ w ≤ 4" and "level 1 ⇒ w ≤ 2".
   - Prop 4 requires M ≥ 3. In our sum cases x ≥ 2p^r − y > 8, so this holds.
   - Forms (c) and (d) may have coinciding exponents (for example m₁ − 3 = m₂). Coincidences only reduce the weight, so the bound w ≤ 4 still holds.
3. **Is the case split complete?**
   - n ≥ 6 is not a leaf.
   - In the product case the factors are even, and their odd parts multiply to p^r. Because p is prime, the odd parts must be p^i and p^{r−i}. **This step needs primality.** p = 7 is a warning sign: L₇(2) is false numerically (‖2·49‖₂ = 8 < 1 + 8), but that failure comes from the sum case, not this step.
   - In the sum case we assume x ≥ y without loss of generality, since addition is commutative.
4. **Is the minimal-counterexample argument sound?**
   - The power-of-2 factor case produces a counterexample at s − a ≥ 1, which is strictly smaller.
   - The induction on r uses L(i) for all s, including s < i, and the theorem is stated for all s ≥ 1.
5. **Bound y ≤ 2^{cr}/p^r:** this uses ‖x‖₂ ≥ log₂ x and ‖y‖₂ ≥ log₂ y, both from (F1), together with x ≥ n/2.
6. **M(x) = s + K:** this needs 2^s(p^r − 2^K) > y for all s ≥ 1. It suffices that 2(p^r − 2^K) > y, which the script asserts in every case.
7. **Numerical consistency:**
   - L₃(r) and L₅(r) were checked on the exact table for every (s, r) with 2^s p^r ≤ 2·10^8: 217 pairs with r ≤ 16 for p = 3, and 145 pairs with r ≤ 11 for p = 5.
   - The **only** violations are at p = 3, r = 16 and at p = 5, r = 10, 11. All of them lie outside the range of Theorem A, and they are consistent with Theorem B.
   - So the data are consistent with the theorem, and the theorem's boundary is real: the statement is false just beyond the range we proved, so it is not trivially true.
8. **Theorem B is independent of every lower-bound argument and of the complexity engine.** The certificate evaluator is self-contained. The only facts used are (F3) and Fekete's lemma.
9. **Novelty search (2026-11-30):**
   - Zhang's paper (v1, the only version) lists Conjecture 2 and leaves the r = 8, 9 and r = 5 cases open.
   - facebookresearch/atlas-lean formalizes Zhang's *bounds* (`complexityL_two_pow_mul_six_pow_bounds`, `…ten_pow_five_bounds`, PR #13699, opened 2026-11-30). It contains no exact values and no disproof.
   - the-omega-institute/trureturing issue #19862 addresses only Question 3.
   - A web search found nothing on Conjecture 2.

   **To the best of our knowledge, neither Theorem A's new cases nor Theorem B appear in the sources reviewed.** Both are modest extensions of a 2024 paper. Theorem A is a short induction using Zhang's own Theorem 1. Independent review is still required.
10. **Second proof?**
   - Theorem B: none needed beyond the certificate, which is directly checkable by hand with a calculator.
   - Theorem A: a second route would be a Lean formalization that takes Zhang's Theorem 1 as an explicit hypothesis. This is planned (see STATE.md). It would at least machine-check the induction and the case analysis.

## 6. Reproduction
```sh
.venv/bin/python verification/check_ax_ic_0004.py        # case table above
.venv/bin/python -I verification/verify_certificates.py   # Theorem B certificates
c++ -O2 -std=c++17 -o build/lcomplexity experiments/cpp/lcomplexity.cpp
.venv/bin/python experiments/python/zhang_conj2.py build/lcomplexity 100000000   # data
.venv/bin/python experiments/python/certificates.py build/lcomplexity 100000000 86093442 156250000
```
