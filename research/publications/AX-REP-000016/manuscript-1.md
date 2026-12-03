> Exploratory research draft. The arguments below have not been independently verified.

# Lemma S_L: the sum-topped bound at every level, and a reduction of AX-IC-0008 (task 45, 2026-12-03)
Hand proof. **Self-reviewed only, unreviewed, not in Lean.** Finite checks are queued as `sl_check.py`.
This does NOT prove AX-IC-0008 at any new level. It moves the whole difficulty onto product-only values.

## Notation (as in proof_level3.md)
- ‖n‖ is the 2-complexity.
- M(n) = clog n − 1, where clog = ⌈log₂·⌉.
- level(n) = ‖n‖ − M(n).
- Every tree value is even.
- Basic facts:
  - (F-a) n ≤ 2^‖n‖ (since 2^a + 2^b ≤ 2^(a+b) and 2^a·2^b = 2^(a+b) for a, b ≥ 1). Hence clog n ≤ ‖n‖ and level ≥ 1.
  - (F-b) The children of a minimal tree are minimal, so ‖x ∘ y‖ = ‖x‖ + ‖y‖ at the root.
  - (F-c) ‖2^m‖ = m, so level(2^m) = 1.
  - (F-d) 2 is the only even y with M(y) = 0, and the only value with ‖y‖ = 1.
- Write H_{<L} for: wt(n) ≤ 2^level(n) for every even n with level(n) < L.

## Lemma S_L
Let L ≥ 1 and assume H_{<L}. Let v have level L and a minimal tree with root +, so v = x + y with ‖v‖ = ‖x‖ + ‖y‖. Choose x ≥ y, and put b = ‖y‖ and δ = M(v) − M(x). Then:
- (a) δ ∈ {0,1} and L = level(x) + b − δ.
- (b) If δ = 1: wt(v) ≤ 1 + max(1, M(y)) ≤ max(2, L). **This case does not use H.**
- (c) If δ = 0 and b ≥ 2: wt(v) ≤ 2^(L−b) + 2^(b−1) ≤ 2^(L−2) + 2.
- (d) If δ = 0 and b = 1: y = 2 and level(x) = L − 1, so wt(v) ≤ wt(x) + 1 ≤ 2^(L−1) + 1. Equality forces wt(x) = 2^(L−1) and 4 | x.

**Consequences:**
- wt(v) ≤ 2^(L−1) + 1, which is at most 2^L.
- **Shape:** if wt(v) > max(L, 2^(L−2) + 2), then *every* minimal sum split of v is v = x + 2 with level(x) = L − 1 and M(x) = M(v).
  - L = 3: the threshold is wt ≥ 5. This is the setting of Lemma S3, which is stronger there.
  - L = 4: wt ≥ 7.
  - L = 5: wt ≥ 11.

### Proof
**(a)**
- x < v ≤ 2x, so clog x ≤ clog v ≤ clog x + 1.
- L = ‖x‖ + ‖y‖ − M(v) = (level(x) + M(x)) + b − (M(x) + δ).

**(b)** Let N = clog x. Then N ≥ 1, x ≤ 2^N, and δ = 1 means v > 2^N. Put r = v − 2^N = y − (2^N − x), so 0 < r ≤ y, and r is even.
- If r = 2^N, then v = 2^(N+1) and wt = 1.
- Otherwise r < 2^N, so wt(v) = 1 + wt(r). Also r ≤ y ≤ 2^(M(y)+1):
  - either r = 2^(M(y)+1) (wt 1);
  - or r is even and < 2^(M(y)+1), so its bits lie in positions 1..M(y) and wt(r) ≤ M(y).
  - If M(y) = 0, then r = 2.
- Finally, by (a) with δ = 1, b = L − level(x) + 1 ≤ L. So M(y) = b − level(y) ≤ b − 1 ≤ L − 1, and 1 + max(1, M(y)) ≤ max(2, L).

**(c)**
- b ≥ 2 gives y ≠ 2, so M(y) ≥ 1 (F-d), and level(y) = b − M(y) ≤ b − 1.
- level(x) = L − b ≥ 1 gives b ≤ L − 1.
- So both summands have level < L, and H gives wt(v) ≤ wt(x) + wt(y) ≤ 2^(L−b) + 2^(b−1).
- f(b) = 2^(L−b) + 2^(b−1) is convex on [2, L−1]. Its endpoint values are both 2^(L−2) + 2.
- If L ≤ 2, the case is vacuous.

**(d)**
- b = 1 means y = 2 (F-d), and level(x) = L − 1. If L = 1 the case is vacuous.
- wt(x + 2) = wt(x) + 1 iff bit 1 of x is 0, i.e. 4 | x. Otherwise there is a carry and the weight is ≤ wt(x).

**Final comparison:** max(2, L) ≤ 2^(L−1) + 1, and 2^(L−2) + 2 ≤ 2^(L−1) + 1 for L ≥ 2. ∎

**Cross-checks against earlier work:**
- L = 3 recovers Lemma S (wt ≤ 5) from Cor 2/4. It is unconditional given Lean.
- L = 4 gives **wt ≤ 9 for sum-topped level-4 values, conditional on Theorem L3** (under review). This matches the R_sum maximum of 9 in the exp-10 receipt (K ≤ 32). The "candidate S4 bound" in FA-L4 is therefore now a hand lemma, conditional on L3.
- The wt-9 shapes are v = x + 2 with x of level 3, wt(x) = 8 and 4 | x. This is half of FA-L4 reopen criterion (i). The other half needs explicit shapes of weight-8 level-3 values, which still do not exist.

## Corollary R (reduction of AX-IC-0008 to "core" values)
**Product level formula.** For a minimal product split v = x·y, put γ = clog x + clog y − clog v ∈ {0,1}. Then level(v) = level(x) + level(y) − 1 + γ.

**Definition.** Call v **core** if all three hold:
- v has no minimal tree with root +;
- every minimal product split v = x·y has γ = 0;
- no minimal product split has a power-of-2 factor.

**Corollary R.** Assume H_{<L}, and let v be the least even number with level L and wt(v) > 2^L. Then v is core. Every minimal split has level(x) + level(y) = L + 1, and 2^L < wt(v) ≤ 2^(L+1).

**Proof.**
- A root + is excluded by S_L.
- If γ = 1, then level(x) + level(y) = L with both ≥ 1, so both are < L. Then wt(v) ≤ wt(x)·wt(y) ≤ 2^L.
- If x = 2^m, then γ = 0 (clog(2^m y) = m + clog y) and level(x) = 1, so level(y) = L. But y < v and wt(y) = wt(v). This contradicts minimality.
- The upper bound comes from any split with γ = 0: wt(v) ≤ 2^(level x + level y) = 2^(L+1). ∎

**Unconditional reformulation (by strong induction on L):** AX-IC-0008 holds iff it holds for all core values.

## What this changes
- The FA-L4 obstruction list shrinks. R1 (sum-topped level 4) is closed, conditional on L3.
- The remaining level-4 problem is the core values:
  - the (1,4,0) family X·y with X = 2^a(2^s+1), a ≥ 0, s ≥ 1, and y not a power of 2;
  - (2,3,0);
  - their fully-bad flattenings.
- In the (1,4)-only HARD family (y sum-topped, wt 9), S_4(d) now *proves* that y = x + 2 with level(x) = 3, wt(x) = 8 and 4 | x. That is a genuine parametric handle, but only if the wt-8 level-3 values can be classified.
- Open question Q-core: how large is the core at each level, and how close does wt/2^L get there? This is measured by sl_check.py.

## Status
- Proved by hand (unreviewed): S_L for all L, conditional on H_{<L}; Corollary R.
- Not proved: AX-IC-0008 at any level ≥ 4.
