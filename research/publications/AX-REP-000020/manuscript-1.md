> Exploratory research draft. The arguments below have not been independently verified.

# Lemma D (non-crossing "+2" distributivity at any factor level), SP, and the crossing identity CI
Task 51, 2026-12-03. Hand proofs, **self-reviewed only. NOT independently reviewed. NOT in Lean.**
Finite check queued: `d_class_check.py`. This does NOT prove AX-IC-0008 at level 4.

Notation is as in lemma_SL_general.md / lemma_T.md. H_{<L} means wt ≤ 2^level for every even value of level < L.
In a least-counterexample argument (Corollary R) we may also assume wt(n) ≤ 2^L for every even n < v with level(n) = L. Call this H_{L,<v}.

## 0. Receipt for lemma_t_check.py (exp 14, task 50). Interpreted here.
- **Guards:** GUARDS PASS at every periodic summary K_done = 16, 20, 24, 28, 32. The final summary is K_done=32 with values=611096, which matches the pinned C4 count. END PHASE and DONE were both printed.
- **Math:** all twelve counters were 0 at every summary: P1, TNC_lev, TNC_H, TNC_sub, TC_pow, TC_top, TC_u, TC_id, TC_bd, TC_levx, TC_C7, CT.
  - So Lemma T (i) and (ii), Corollary T and P1 have no finite counterexample among values with ‖v‖ ≤ 32 and level ≤ 4.
- **Max wt on Corollary T splits:**
  - L=2: 4 at 156;
  - L=3: 6 at 636;
  - L=4: 10 at 11772.
  - Each equals the bound 2^(L−1)+2, so the bound is tight at L = 2, 3, 4.
- **Crossing splits on level-1 Z:**
  - The y = 2^N subcase never occurs (0 at every L). That is consistent: 2^N − 2 never gives a minimal +2 split.
  - The max crossing wt at L=4 is 8, at 1049588 = 2^20 + 1012. TC_bd held there, with s ≥ 7.
- **Hand checks:**
  - 636: the receipt watch list contains (6, 106, 104, 'nc', (624, 4), p1=1). That gives wt(624) = 4 and wt(636) = 6, as in lemma_T.md.
  - 11772: the receipt watch list contains (6, 1962, 1960, 'nc', (11760, 8), p1=1). So 1962 = 1960 + 2 *is* a minimal +2 split, wt(11760) = 8 and wt(11772) = 10, as in lemma_T.md.
- **Core coverage at K=32:**
  - (L, only1, class) counts:
    - (2,T,T) = 24;
    - (2,T,resid) = 1 (1080, level 2, already covered by Zhang Cor 4);
    - (3,T,T) = 569;
    - (3,F,resid) = 255, max wt 8 at 9720;
    - (4,T,T) = 8704, max wt 10 at 11772;
    - (4,F,T) = 126, max wt 10 at 38900;
    - (4,F,resid) = 7320, max wt 16 at 17760240.
  - **There is no (L, only1=True, P1) row and no (L≥3, only1=True, resid) row.** So in range, every (1)-only core value at L = 3, 4 has a Corollary T split. That is finite evidence that (conditional on H_{<L}) Corollary T closes the whole (1)-only core family. It is not a proof that such a split always exists.
  - The level-4 residual top (no Cor-T/P1 split) is wt 16, attained by 284102640, 275750640, 275746800, … (all pattern (1,2)) and by 17760240. These are tight, not violations: 16 = 2^4.
- **Verdict:** PASS. No failed approach is recorded. The criterion-(iii) attack below proceeds.

## 1. Lemma D (general non-crossing +2)
Let v have level L, with a minimal product split v = Z·Y (γ arbitrary), where Y has a minimal sum split Y = x + 2 (‖x‖ = ‖Y‖ − 1).
Suppose clog(Z·x) = clog v (non-crossing) and level(Z) ≤ L − 1. Then under H_{<L}:
  **wt(v) ≤ 2^(L−1) + 2^level(Z) ≤ 2^L.**

*Proof.*
- v = Zx + 2Z, so wt(v) ≤ wt(Zx) + wt(Z).
- ‖Zx‖ ≤ ‖Z‖ + ‖x‖ = ‖v‖ − 1 and clog(Zx) = clog v, so level(Zx) ≤ L − 1. Also Zx is even, so H gives wt(Zx) ≤ 2^(L−1).
- level(Z) ≤ L − 1, so H gives wt(Z) ≤ 2^level(Z) ≤ 2^(L−1). ∎

Remarks:
- Lemma T(i) is the case level(Z) = 1. The new content is that **no restriction on level(Z) is needed beyond < L**.
- For a γ=0 split, level(Z) = L + 1 − level(Y). So the hypothesis level(Z) ≤ L−1 is the same as level(Y) ≥ 2.
- **Tight witness 17760240 = 2040 · 8706** (receipt watch: (2040, 8706, 8704, 'nc', (17756160, 8), p1=0)):
  - Z = 2040 = 6·10·34 has level 3 and wt 8. Y = 8706 = 8704 + 2 has level 2.
  - Zx = 17756160 has wt 8 = 2^3 and level ≤ 3.
  - Lemma D gives wt ≤ 8 + 8 = 16, which equals wt(v). So **the FA-L4 tight witness is closed by Lemma D**, conditional on H_{<4} (Theorem L3), and with zero slack.

## 2. Lemma SP (sum-topped factor without a δ=0 +2 split)
Let v have level L, with a minimal split v = Z·Y, where Y is sum-topped, level(Y) ≥ 2, and level(Z) ≤ L − 1.
Suppose Y has **no** minimal sum split Y = x + 2 with clog x = clog Y. Then under H_{<L}:
  wt(Y) ≤ 2^(level Y − 1), and hence wt(v) ≤ 2^(level Z + level Y − 1) = 2^(L − γ) ≤ 2^L.

*Proof.*
- Y has some minimal sum split, and S_L case (d) is exactly "+2 with δ = 0". So the split falls under (b) or (c) of Lemma S_L at level ℓ = level(Y) ≤ L. (When ℓ = L, S_L only needs H_{<L}.)
- (b) gives wt(Y) ≤ max(2, ℓ) ≤ 2^(ℓ−1) for ℓ ≥ 2.
- (c) needs ℓ ≥ 3 and gives wt(Y) ≤ 2^(ℓ−2) + 2 ≤ 2^(ℓ−1).
- wt(Z) ≤ 2^level(Z) by H (level Z < L), or by Zhang Cor 2 if level Z = 1. ∎

## 3. Crossing identity CI (exact arithmetic)
Let v = Z·Y with Y = x + 2, and K = clog v. Write Z = 2^a·o with o > 1 odd, and suppose K ≥ clog Z + 2 (true when γ=0 and Y ≥ 4).
Suppose the split is crossing: Z·x ≤ 2^(K−1). Put j = K − 2 − a. Then:
  **Y = 2⌈2^j / o⌉, x = 2⌊2^j / o⌋, and wt(v) = 1 + wt(r), where r = (−2^j) mod o ∈ [1, o−1].**

*Proof.*
- Put u = v − 2^(K−1) and t = 2^(K−1) − Zx.
  - u > 0 because clog v = K.
  - t ≥ 0 by crossing.
  - u + t = 2Z.
- Since 2Z | Zx (x even) and 0 ≤ t < 2Z, we get t = 2^(K−1) mod 2Z.
- Since K − 1 ≥ a + 1, this equals 2^(a+1)·(2^j mod o). So u = 2^(a+1)·r with r = o − (2^j mod o), which lies in [1, o−1] because o > 1 is odd.
- u < 2^(a+1)·o < 2^(clog Z + 1) ≤ 2^(K−1), so the bits of 2^(K−1) and u are disjoint, and wt(v) = 1 + wt(r).
- Y = v/Z = (2^(K−1) + 2^(a+1) r)/(2^a o) = 2(2^j + r)/o = 2⌈2^j/o⌉. ∎

Checks:
- 132 = 6·22: o = 3, K = 8, j = 5, r = 1, wt = 2. ✓
- 11772 = 1962·6, in the orientation Z = 1962: o = 981, K = 14, j = 11, ⌈2048/981⌉ = 3 (Y = 6 ✓), r = 2943 − 2048 = 895 = 1101111111₂, wt = 1 + 9 = 10. ✓

**Meaning.** On a crossing +2 split, Y is *determined* by (Z, K). The weight is 1 + wt((−2^j) mod o), a pure residue of a power of 2 modulo the odd part of Z.
- For o = 2^s+1 we have −2^j ≡ ±2^(j mod s), so r ∈ {2^i, 2^s − 2^i + 1} and wt ≤ 1 + max(1, s). That recovers Lemma T(ii).
- For general level-2 or level-3 Z, CI alone gives only wt(v) ≤ 1 + clog o, which is unbounded.
- The missing ingredient must link r to the constraint that x = 2⌊2^j/o⌋ has level(Y) − 1. **Open.**

## 4. Effect on FA-L4 criterion (iii) (all conditional on Theorem L3 = H_{<4})
Every level-4 core value has an atom-split v = Z·F, with F sum-topped (flatten any minimal tree; the atoms are sum-topped or 2, and 2 is excluded by core). For such a split, write ℓ = level F:
- ℓ = 4: P1 / Corollary T apply (proved).
- ℓ ∈ {2, 3}:
  - no δ=0 +2 split ⇒ SP (proved);
  - δ=0 +2, non-crossing ⇒ Lemma D (proved);
  - δ=0 +2, crossing ⇒ **DC, open**.
- ℓ = 1: this split gives no bound.

So criterion (iii) reduces to two residual classes:
- **DC-only:** every usable split is a crossing +2 with level(Z) ≥ 2;
- **NONE:** all sum-topped factors have level 1.

d_class_check.py measures both classes exactly, for ‖v‖ ≤ K.

## Pre-registered reading of the d_class_check receipt
- A nonzero violation count for D, SP or CI refutes the corresponding hand proof. Record it as FA-D1 and stop using it.
- If DC-only = NONE = 0 at L=4 for all K_done, then in range Lemmas T/D/SP/P1 cover all level-4 core values.
  - The level-4 case of AX-IC-0008 would then reduce to the **existence** statement "every level-4 core value has a T/D/SP split". That is a finite-evidence conjecture (call it E4), not a theorem.
- If DC-only > 0, the next step is CI: find an inequality wt(r) ≤ 2^L − 1 from the level constraint on x. Use the printed (o, j, r, wt(r), wt(Z), level x) witnesses.
- If NONE > 0, these are products of level-1 atoms only. Examine whether Lemma G (level-3 grouping) applies.
