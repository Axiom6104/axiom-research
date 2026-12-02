# ℓ(n) ≤ ‖n‖₂, and a constant-factor form of AX-IC-0008

## Definitions
- **ℓ(n):** the length of a shortest addition chain for n.
- **‖n‖₂:** the 2-complexity, the fewest 2's needed to write n using + and ×.
- **wt(n):** the binary weight (number of 1-bits).
- **M(n):** ⌈log₂ n⌉ − 1. **level(n):** ‖n‖₂ − M(n).

## Theorem A (formally verified as `chainLen_le_C2`)
For every even n ≥ 2, ℓ(n) ≤ ‖n‖₂.

**Proof.** We show by induction on a 2-expression E with k twos and value v that some addition-chain element set S (1 ∈ S, every other element a sum of two elements of S) has v ∈ S and |S| ≤ k + 1.
- **E = 2:** take S = {1, 2}.
- **E = X + Y:** take S = S_X ∪ S_Y ∪ {x + y}. Both S_X and S_Y contain 1 and 2, because the least element > 1 of any such set must be 1 + 1. So |S| ≤ (k_X + 1) + (k_Y + 1) − 2 + 1 = k + 1.
- **E = X · Y:** take S = S_X ∪ x·S_Y. Each x·c with c ≠ 1 equals x·a + x·b, and x·1 = x already lies in S_X. So |S| ≤ (k_X + 1) + (k_Y + 1) − 1 = k + 1.

Listing S in increasing order gives an addition chain of length |S| − 1. Its summands are strictly smaller because they are positive. ∎

**Faithfulness of the Lean definition.** The `IsChain` set formulation was brute-forced literally for n ≤ 22. It agrees with a standard ascending-chain search. The values are 0, 1, 2, 2, 3, 3, 4, 3, 4, 4, 5, 4, 5, 5, 5, 4, 5, 5, 6, 5, 6, 6.

## Corollary B (conditional on Schönhage 1975, [SEC])
**Input.** Schönhage (Theoret. Comput. Sci. 1 (1975) 1–12) proved ℓ(n) ≥ log₂ n + log₂ wt(n) − 2.13. We know this only through secondary sources that agree with each other; the original was not read.

**Statement.** For every even n,

  ‖n‖₂ ≥ log₂ n + log₂ wt(n) − 2.13,

and therefore, since log₂ n − ⌈log₂ n⌉ > −1,

  wt(n) < 2^(level(n) + 2.13) < 4.38 · 2^level(n).

This is AX-IC-0008 up to a constant factor of at most 4.38, for all even n.

## Remark C (relation to the addition-chain conjecture)
Flammenkamp's addition-chain page ([SEC]; we have not checked how the statement is worded there) lists as open the constant-free bound ℓ(n) ≥ λ(n) + log₂ ν(n), where λ(n) = ⌊log₂ n⌋.
- **If it holds, AX-IC-0008 follows.** For n not a power of 2 we have M(n) = λ(n). Theorem A then gives level(n) ≥ log₂ wt(n). For n a power of 2, wt(n) = 1 and the claim is trivial.
- **So AX-IC-0008 is the weaker statement.** It restricts the chain conjecture to chains that come from formulas.
- **A counterexample to AX-IC-0008 would disprove that chain conjecture.**

## Originality
- Theorem A is elementary and very likely folklore. The analogous ℓ(n) ≤ ‖n‖ − 1 for ordinary complexity is surely known. We do not claim it as new.
- Corollary B and Remark C apply known results to Zhang's level and to our conjecture AX-IC-0008. They have not been checked against the literature.
