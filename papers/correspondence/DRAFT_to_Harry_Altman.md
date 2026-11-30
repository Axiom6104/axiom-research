# DRAFT — NOT SENT. Requires explicit approval from the supervising researcher before sending.

**To:** Harry Altman. The contact address must be confirmed by the supervisor; Axiom has not looked it up or recorded it.
**From:** [Supervising researcher's name and affiliation]
**Subject:** Request for an expert look: 2-complexity of powers of 6 and 10 (follow-up to Zhang 2024)

---

Dear Dr. Altman,

Your papers on integer complexity, especially on low-defect numbers and stability, are the closest existing work to a small result we have obtained on the 2-complexity introduced by P. Zhang (INTEGERS 24 (2024), A109). I would be grateful for your opinion on its correctness and novelty, if you have time.

In brief:
- **(i)** We determine ‖2^m·6^r‖₂ = m + 3r for r ≤ 9 and ‖2^m·10^r‖₂ = m + 4r for r ≤ 5, which closes the cases Zhang left open. The proof is an induction over the factorization structure, combined with Zhang's level-≤2 classification.
- **(ii)** Zhang's Conjecture 2 fails. Writing 2·3^16 = 2 + 2(3^16 − 1) with its cyclotomic factorization gives ‖6^16‖₂ ≤ 47 < 48, and similarly ‖10^10‖₂ ≤ 39 < 40.

The remaining questions seem close to your methods:
- the least failing exponent (between 10 and 16 for 6^r);
- a "level 3" classification for 2-complexity;
- whether 2^s·3^r is eventually "stable" in s, in the sense of your stabilization results.

A draft manuscript is attached. I should say plainly that the work was carried out with substantial assistance from an AI research system under my supervision. The counterexamples and the conditional induction were also checked in Lean.

With thanks and best regards,
[Name]
