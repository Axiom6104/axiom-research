# DRAFT — NOT SENT. Requires explicit approval from the supervising researcher before sending.

**To:** Pengcheng Zhang. The contact address must be confirmed by the supervisor from the author's own webpage or the INTEGERS paper; Axiom has not looked it up or recorded it.
**From:** [Supervising researcher's name and affiliation]
**Subject:** Your 2-complexity paper (INTEGERS 24, A109): the open cases of Theorem 2 and Conjecture 2

---

Dear Dr. Zhang,

I am writing about your paper *The 2-complexity of even positive integers* (INTEGERS 24 (2024), A109; arXiv:2411.19364). In following up on it, we obtained two results that I would be grateful if you could look at, both for correctness and to tell us whether they are already known to you.

1. **The open cases of Theorem 2.** For all m ≥ 0 we obtain
   - ‖2^m·6^r‖₂ = m + 3r for r = 8, 9, and
   - ‖2^m·10^5‖₂ = m + 20.

   The proof is an induction on r over the multiplicative structure. In the product case the odd parts split as p^i·p^{r−i}. The sum case reduces to your Corollaries 2 and 4, through a binary-weight argument for 2^s p^r − 2^j. The argument stops exactly where a classification of numbers with ‖n‖₂ = ⌈log₂ n⌉ + 2 would be needed (r = 10 for 6^r, r = 6 for 10^r).

2. **Conjecture 2.** It appears to fail for large r, as you suggested it might. Explicitly:

       2·3^16 = 2 + 2^5·(2 + 2^3(2 + 2^3))·(2 + 2^2(2 + 2^2(2 + 2^11)))

   uses 32 twos, so ‖6^16‖₂ ≤ 15 + 32 = 47 < 48. Similarly ‖10^10‖₂ ≤ 39 < 40. By submultiplicativity, ‖2^m 6^r‖₂ ≤ m + 3r − 1 for every r ≥ 16, and ‖2^m 10^r‖₂ ≤ m + 4r − 1 for every r ≥ 10. The mechanism is the familiar one behind ‖5^6‖ = 29 in integer complexity: 3^16 − 1 has many small cyclotomic factors.

Our exact computations up to 2·10^9 find no failure for 6^r with r ≤ 15, or for 10^r with r ≤ 9, at the values of m they reach. The smallest failing exponents are therefore between 10 and 16, and between 6 and 10, respectively.

A short manuscript with complete proofs is attached. The counterexamples and the induction (with your Corollaries 2 and 4 as explicit hypotheses) have also been checked in the Lean proof assistant.

I want to be transparent that this work was done with substantial assistance from an AI research system, under my supervision. That is one reason we would especially value an expert's check.

Specifically, we would appreciate knowing:
- whether you were already aware of the counterexamples, or of the exact values for r = 8, 9 and r = 5;
- whether the published INTEGERS version differs from arXiv v1 in any statement we rely on (Corollaries 2 and 4, Theorem 2, Conjecture 2);
- any errors you notice.

Thank you for your time and for the interesting paper.

With best regards,
[Name]

---
*Attachment (when approved): `papers/2complexity/main.pdf`, once compiled. LaTeX is not yet installed in this environment.*
