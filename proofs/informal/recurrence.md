# The integer-complexity recurrence is correct

**Status:** Informal proof, self-reviewed only. Previously established (folklore; the
recurrence is Guy's, used by every algorithm in the literature, e.g. Arias de Reyna &
van de Lune arXiv:1404.2183). Written out here because our code depends on it.
Not yet formalized in Lean.

## Definitions

An *expression* is a finite binary tree. Each leaf is the constant `1` and each internal
node is labelled `+` or `×`. (Parenthesised infix expressions with `+`, `×` and the
literal 1 parse into exactly these trees, and every such tree prints as one. An n-ary
sum or product is a nested binary one with the same number of leaves.)

- `val(e)` is defined recursively: `val(1) = 1`, `val(e₁+e₂) = val(e₁)+val(e₂)`,
  `val(e₁×e₂) = val(e₁)·val(e₂)`. By induction, `val(e) ≥ 1`.
- `ones(e)` is the number of leaves.
- For n ≥ 1, **C(n) = min{ ones(e) : val(e) = n }**. The set is non-empty because the
  left-nested sum of n ones has value n, so C(n) ≤ n. The minimum exists because the
  set is a non-empty subset of ℕ.

## Theorem

C(1) = 1. For n ≥ 2, C(n) = R(n), where

    R(n) = min( min_{1≤a≤n−1} C(a)+C(n−a),  min_{a·b=n, a,b≥2} C(a)+C(b) ).

(The first minimum is over a non-empty set when n ≥ 2. The second may be empty, for
example when n is prime, and is then omitted. By symmetry it suffices to take a ≤ n/2 in
the first and a ≤ √n in the second.)

## Proof

**C(1) = 1.** Every expression has at least one leaf, so C(1) ≥ 1, and the expression
`1` gives C(1) ≤ 1.

**C(n) ≤ R(n) for n ≥ 2.** Suppose n = a + b with a, b ≥ 1. Take expressions e_a and
e_b that attain C(a) and C(b). Then `e_a + e_b` has value n and C(a)+C(b) leaves. The
same argument with `×` covers n = a·b. Hence C(n) is at most every term of R(n).

**C(n) ≥ R(n) for n ≥ 2.** Let e attain C(n). Then e is not a leaf, since a leaf has
value 1 ≠ n, so e = e₁ ∘ e₂ with ∘ ∈ {+, ×}. Write vᵢ = val(eᵢ) ≥ 1. Then
ones(e) = ones(e₁) + ones(e₂) ≥ C(v₁) + C(v₂), by the definition of C as a minimum.

- *Case ∘ = +.* Here v₁ + v₂ = n with v₁, v₂ ≥ 1, so ones(e) ≥ C(v₁) + C(n − v₁),
  which is a term of R(n).
- *Case ∘ = ×.* Here v₁·v₂ = n. Suppose v₁ = 1. Then val(e₂) = n and
  ones(e₂) = ones(e) − ones(e₁) ≤ ones(e) − 1 < C(n), which contradicts the definition
  of C(n). So v₁ ≥ 2, and likewise v₂ ≥ 2. Hence ones(e) ≥ C(v₁) + C(v₂), which is a
  term of R(n).

Either way C(n) = ones(e) ≥ R(n). ∎

**Well-foundedness.** Every term of R(n) refers only to values smaller than n:
a, n−a < n in the additive case, and a, b ≤ n/2 < n in the multiplicative case. So the
recurrence determines C uniquely by strong induction, and computing C(1), C(2), … in
increasing order is valid. This is why the code fills its table in increasing order.

## Pruning lemma used by `complexity_pruned` and `complexity.cpp`

Let E(k) = max{ n : C(n) ≤ k }, and let lb(m) = min{ k : E(k) ≥ m }. Then
**C(m) ≥ lb(m)**: if C(m) = j then m ≤ E(j), so lb(m) ≤ j. Also, lb is non-decreasing,
because E is non-decreasing (the sets {n : C(n) ≤ k} grow with k).

For a ≤ n/2, n − a ≥ ⌈n/2⌉, so C(a) + C(n−a) ≥ lb(a) + lb(⌈n/2⌉). The right side is
non-decreasing in a. Therefore, once lb(a) + lb(⌈n/2⌉) ≥ best, no a' ≥ a gives a sum
smaller than `best`, and stopping the scan cannot change the minimum. ∎

**Dependency.** The code uses the closed form E(3m) = 3^m, E(3m+1) = 4·3^(m−1),
E(3m+2) = 2·3^m (k ≥ 2), with E(1) = 1. This is a classical theorem (attributed to
Selfridge; see Guy 1986) that we have **not** proved here. We validated it in three ways:
(a) against OEIS A000792 for k ≤ 300; (b) for every k with E(k) ≤ 10⁸, as the maximum in the C++ table. This is only a
*consistency* check, not an independent one, because that table was produced with
the same pruning; (c) indirectly, since the
pruned engine agrees exactly with the unpruned reference on n ≤ 2000 and with OEIS
A005245 on n ≤ 10⁴.

**Pending proof obligation (PO-1).** Write out a proof of the E(k) closed form (the
Selfridge bound). This is the natural first Lean target.
