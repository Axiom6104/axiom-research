# PO-1: the largest number of complexity ≤ k, and the Selfridge lower bound

**Status:** informally proved (self-reviewed only). Lean formalization: see
`proofs/lean/AxiomIC/MaxValue.lean` and STATE.md for its status.
**Originality:** none. This is a classical result:
- the lower bound 3 log₃ n "can be deduced from" Mahler & Popken (1953) and "was explicitly proved by" Selfridge, according to Altman 2018 (arXiv:1606.03635, §1, [FT]);
- the closed form for E(k) is OEIS A000792, as recorded by Guy 1986 ([SEC]).

We write it out because our code depends on it and because it is the first target for
formalization. We found no prior formalization (one search, 2026-11-30).

## Definitions
Expressions, `val` and `ones` are as in `recurrence.md`: binary trees with leaves 1 and
internal nodes + or ×. For n ≥ 1, C(n) = min{ones(e) : val(e) = n}.

**Definition of E.** Define E : ℕ≥1 → ℕ by

    E(1)=1, E(2)=2, E(3)=3, E(4)=4,   E(k+3) = 3·E(k) for k ≥ 2.

**Closed form (Lemma 0).** For m ≥ 0:
- E(3m+3) = 3^{m+1};
- E(3m+4) = 4·3^m;
- E(3m+2) = 2·3^m.

*Proof.* Induction on m. The base cases E(3) = 3, E(4) = 4 and E(2) = 2 hold, and
E(k+3) = 3E(k) multiplies each formula by 3. The case k = 1 is excluded from the
recursion, which is consistent: 4·3^0 is E(4), not E(1). ∎

This agrees with the formula used in the code (`max_value_table`), and the test suite
checks it against OEIS A000792 for k ≤ 300.

## Theorem (PO-1)
For every k ≥ 1:
1. **(Upper bound)** every expression e with ones(e) = k has val(e) ≤ E(k);
2. **(Attainment)** some expression e with ones(e) = k has val(e) = E(k);
3. **(Characterization)** E(k) = max{n ≥ 1 : C(n) ≤ k};
4. **(Selfridge bound)** E(k)³ ≤ 3^k. Consequently n³ ≤ 3^{C(n)} for every n ≥ 1, i.e. C(n) ≥ 3 log₃ n, and C(3^m) = 3m for every m ≥ 1.

## Lemmas

**Lemma A (shift).** For k ≥ 2, E(k+3) = 3E(k). This is the definition.

**Lemma B (strict monotonicity).** For k ≥ 1, E(k) < E(k+1).

*Proof.* For k = 1, 2, 3, 4: 1 < 2 < 3 < 4 < 6 = E(5). For k ≥ 5, write k = j+3 with
j ≥ 2. Then E(k) = 3E(j) < 3E(j+1) = E(k+1) by induction, using Lemma A twice
(j ≥ 2 and j+1 ≥ 2). ∎

Hence E is non-decreasing on k ≥ 1, and E(k) ≥ k ≥ 1. The second claim follows from
E(1) = 1 and strict increase.

**Lemma C (products).** For i, j ≥ 1, E(i)·E(j) ≤ E(i+j).

*Proof.* Strong induction on i + j.
- *Case i ≥ 5.* Write i = i'+3 with i' ≥ 2, and note i'+j ≥ 2. Then
  E(i)E(j) = 3E(i')E(j) ≤ 3E(i'+j) = E(i'+j+3) = E(i+j), by the induction hypothesis and Lemma A.
- *Case j ≥ 5.* This is symmetric.
- *Case 1 ≤ i, j ≤ 4.* Check the 16 pairs directly using the values E(1..8) = 1, 2, 3, 4, 6, 9, 12, 18:

  | i \ j | 1 | 2 | 3 | 4 |
  |---|---|---|---|---|
  | 1 | 1 ≤ 2 | 2 ≤ 3 | 3 ≤ 4 | 4 ≤ 6 |
  | 2 | 2 ≤ 3 | 4 ≤ 4 | 6 ≤ 6 | 8 ≤ 9 |
  | 3 | 3 ≤ 4 | 6 ≤ 6 | 9 ≤ 9 | 12 ≤ 12 |
  | 4 | 4 ≤ 6 | 8 ≤ 9 | 12 ≤ 12 | 16 ≤ 18 |

  All 16 hold. ∎

**Lemma D (sums).** For i, j ≥ 1, E(i) + E(j) ≤ E(i+j).

*Proof.*
- *If i = 1:* E(1) + E(j) = E(j) + 1 ≤ E(j+1), by Lemma B and integrality.
- *If j = 1:* this is symmetric.
- *If i, j ≥ 2:* E(i), E(j) ≥ 2, and x + y ≤ xy for x, y ≥ 2 (because (x−1)(y−1) ≥ 1). So E(i) + E(j) ≤ E(i)E(j) ≤ E(i+j) by Lemma C. ∎

**Lemma E (cube).** For k ≥ 1, E(k)³ ≤ 3^k.

*Proof.*
- *For k = 1..4:* 1 ≤ 3, 8 ≤ 9, 27 ≤ 27 and 64 ≤ 81.
- *For k ≥ 5, k = j+3 with j ≥ 2:* E(k)³ = 27E(j)³ ≤ 27·3^j = 3^k. ∎

## Proof of the Theorem

**(1)** Structural induction on e. Every expression has ones(e) ≥ 1.
- *Leaf:* val = 1 = E(1).
- *e = e₁ + e₂ with kᵢ = ones(eᵢ) ≥ 1:* val(e) = val(e₁) + val(e₂) ≤ E(k₁) + E(k₂) ≤ E(k₁+k₂), by the induction hypothesis and Lemma D.
- *e = e₁ × e₂:* val(e) = val(e₁)val(e₂) ≤ E(k₁)E(k₂) ≤ E(k₁+k₂), by the induction hypothesis (with factors ≥ 0) and Lemma C.

**(2)** Let 3 denote (1+1+1). Use the expressions 1, 1+1, (1+1+1), (1+1)×(1+1) for
k = 1..4, and for k ≥ 5 take 3 × e_{k−3}. The counts of ones and the values follow the
same recursion as E.

**(3)** Let S_k = {n ≥ 1 : C(n) ≤ k}.
- *E(k) ∈ S_k:* the expression from (2) has value E(k) and k ones, so C(E(k)) ≤ k.
- *E(k) is the largest element:* if n ∈ S_k, take an optimal e for n, with ones(e) = C(n) ≥ 1. By (1), n ≤ E(C(n)) ≤ E(k), since E is monotone (Lemma B).

**(4)** Lemma E gives E(k)³ ≤ 3^k. For n ≥ 1, (3) with k = C(n) gives n ≤ E(C(n)), so
n³ ≤ E(C(n))³ ≤ 3^{C(n)}.

For n = 3^m with m ≥ 1:
- *Lower bound:* 3^{3m} ≤ 3^{C(3^m)}, so C(3^m) ≥ 3m because 3^x is strictly increasing.
- *Upper bound:* (2) with k = 3m gives an expression of value E(3m) = 3^m (Lemma 0), so C(3^m) ≤ 3m. ∎

## Boundary cases
- **k = 1:** E(1) = 1, and every expression with one leaf is `1`.
- **n = 1:** C(1) = 1, and 1 ≤ 3.
- **The recursion starts at k ≥ 2,** because E(4) ≠ 3E(1) (4 ≠ 3). Both Lemma A and the induction steps assume j ≥ 2.
- **No real logarithms** appear in the formal statement. "C(n) ≥ 3 log₃ n" is the integer statement n³ ≤ 3^{C(n)}.

## Adversarial self-review
- **Circularity?** No. Parts (1), (2) and Lemmas A–E use only the definition of E and structural induction. The C++ pruning depends on PO-1, but PO-1 does not depend on the code.
- **Hidden assumption in (3)?** It needs C(n) ≥ 1 so that E(C(n)) is in the range where E is monotone. This holds because every expression has at least one leaf.
- **Lemma C base table:** recomputed in Python, and the Lean proof checks it by `decide`.
- **Is Lemma D tight?** Equality holds at (1,1), (1,2), (2,2), (1,3) and others. That's fine; only ≤ is needed.
- **Independence from the conjecture:** nothing here concerns powers of 2.

## Significance
PO-1 is a foundational lemma, not a new result. It removes the one unproved assumption
(ER-2) from our computational pipeline. Once formalized, it is a reusable, checkable
basis for every defect-based argument, since δ(n) ≥ 0 is exactly the Selfridge bound.
