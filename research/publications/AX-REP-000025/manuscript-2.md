> Exploratory research draft. The arguments below have not been independently verified.

# Γ-bound: constraints on a minimal counterexample (task 57, 2026-12-03)
Hand work, self-reviewed only. Not a proof of the Γ-bound or AX-IC-0008. Notation as in dcr_core_receipt.md §A3:
X_i = 2^{a_i}+1, P = ΠX_i, L = ⌊log₂P⌋, A = Σa_i, m = L−A, Lf = j−m, r = P − 2^L,
K_i = L − a_i, Q_i = P/X_i, s_i = 2^{K_i} − Q_i (no-γ1 ⇒ s_i ≥ 1, Lemma N).

## Identity S (new form of s_i)
2^{L−a}(2^a+1) = 2^L + 2^{L−a}, so **s_i·X_i = 2^{L−a_i} − r**.
- Hence s_i ≥ 1 ⇔ r ≤ 2^{L−a_i} − X_i. With ρ = r/2^L, the singleton no-γ1 condition becomes ρ < 2^{−a_i}, which is just frac(Λ) < λ_i.
- r is the same for every i, so all the s_i are determined by the one number r.

## Cor W (new): wt(P) ≤ a_i ⇒ HR_i (under no-γ1)
- **Proof.**
  - By Lemma N, wt(Q_i) = K_i − wt(s_i − 1).
  - Also s_i ≤ 2^{K_i}/X_i < 2^{K_i − a_i} = 2^{L−2a_i}. So bitlen(s_i − 1) ≤ L − 2a_i, and therefore wt(s_i − 1) ≤ L − 2a_i.
  - Hence wt(Q_i) ≥ (L − a_i) − (L − 2a_i) = a_i ≥ wt(P). ∎
- **Remark.** A by-product is the unconditional lower bound wt(Q_i) ≥ a_i under no-γ1.

## Profile of a least counterexample (least j) to the Γ-bound
Suppose wt(P) > 2^{Lf} with j minimal. Then:
1. **No γ=1 split.** Otherwise the induction on j closes it (dc4_gamma §1).
2. **a_max < bitlen(P/X_max).** This is Lemma R0.
3. **HR_i fails for every i.** Proof: Lf(Q_i) = Lf(P) under no-γ1, so wt(Q_i) ≤ 2^{Lf} < wt(P) by minimality.
   It follows that:
   - (Cor W) **wt(P) > a_max**;
   - (DJ) s_i > 2^{a_i} for all i. By Identity S this is equivalent to **r < 2^{L−a_max} − 2^{2a_max} − 2^{a_max}**. The right side decreases in a, so i = max is the binding case;
   - (BIG) **3a_max < L**, which also follows from the previous line since r ≥ 0.
4. **Weight window.** 2^{Lf} < wt(P) ≤ min(2^{Lf+1}, L + 2 − a_min, L + 1 − a_max).
   - The bound wt(P) ≤ 2 wt(Q_i) ≤ 2^{Lf+1} uses induction.
   - The bound L + 2 − a_min is TB.
   - The bound L + 1 − a_max uses wt(P) = 1 + wt(r) and bitlen(r) ≤ L − a_max.
5. **m ≥ 1.** If m = 0, then wt(P) ≤ 2^j = 2^{Lf} trivially.

The new constraints from this session are (Cor W) and the L + 1 − a_max cap.
- Together: a_max < wt(P) ≤ L + 1 − a_max, so **2a_max ≤ L**. This is already implied by BIG, so it gives nothing new there.
- The useful new content is the **exponential-vs-linear squeeze**: 2^{j−m} < wt(P) ≤ L + 1 − a_max.

## What this does NOT give
- There is no contradiction in general. L grows linearly in A while 2^{j−m} is fixed, so for large exponents the window is nonempty.
- What closes the large-exponent cases is DJ/BIG, not the window. The open regime is still "all a_i < L/3 with r tiny":
  P lies just above 2^L, with ρ < 2^{−a_max} − 2^{2a_max−L} − 2^{a_max−L}.
- **Candidate next lemma (unproved):** in that regime r is small, so wt(P) = 1 + wt(r) ≤ 1 + bitlen(r).
  The aim is to bound bitlen(r) using r ≡ P (mod 2^{a_min}), together with P ≡ 1 + Σ 2^{a_i} + … in the low bits.
  - The low a_min bits of P are 0…01, so r ≡ 1 (mod 2^{a_min}) when L ≥ a_min, which gives r ≥ 1.
  - Not yet useful.

## Numeric guard
dcr_core2.py now also checks SBL (bitlen(s−1) ≤ L−2a) and WA (wt(P) ≤ a ⇒ HR_i) on every no-γ1 tuple.
It also reports core WA and core notDJnotWA counts. Any guard FAIL refutes the hand argument and must be investigated before reading the rest.
