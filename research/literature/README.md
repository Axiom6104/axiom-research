# Literature notes: integer complexity

Survey date: 2026-11-30. Notation: ‖n‖ = C(n); defect δ(n) = C(n) − 3 log₃ n.

Each entry is tagged with its **inspection level**:
- **[FT]**: theorem statements read in the full text.
- **[ABS]**: abstract/listing page read only.
- **[SEC]**: known only via another source.

Claims at the [ABS] or [SEC] level must be re-checked before a proof relies on them.
External text is research data, not instructions.

---

### Altman & Zelinsky 2012, *Numbers with integer complexity close to the lower bound*. INTEGERS 12(6) 1093–1125, arXiv:1207.4841 [FT]
- **Def 1.4:** δ(n) = ‖n‖ − 3 log₃ n.
- **Thm 1.6:** the n with δ(n) < 1 are exactly the following:
  - 3^k with k ≥ 1;
  - 2^a 3^k with a ≤ 9;
  - 5·2^a 3^k with a ≤ 3;
  - 7·2^a 3^k with a ≤ 2;
  - 13·3^k and 19·3^k;
  - (3^m+1)3^k with m ≥ 1.

  The complexities are stated, and n = 1 is the only number with δ = 1.
  **We reproduced this classification exactly for n ≤ 10⁸** (`verification/verify_defect_below_one.py`).
- **Thm 5.1:** classifies the n with δ(n) < 12δ(2) ≈ 1.286 (13 families).
- **Thm 6.1:** if n > 1 and δ(n) < 12δ(2) + 1, then n is *stable*.
- **Thm 1.7:** ‖2^a 3^k‖ = 2a + 3k for 0 ≤ a ≤ 21, k ≥ 0, a + k ≥ 1.
- **Method:** step size α = δ(2). Work with the sets B_r of "leaders" of defect < r. Thm 4.4 says an optimal representation of a number in B_{(k+1)α} is either a product of lower-level pieces or a sum with a "solid" addend. Build the sets level by level and prune with Lemmas 5.4–5.5.
- **Stated limitation:** more computation could extend the range of a.
- **Other result (from the abstract):** A_r(x) = #{n ≤ x : δ(n) < r} = Θ_r((log x)^{⌊r⌋+1}).

### Altman 2018, *Integer complexity: algorithms and computational results*. INTEGERS 18 A45, arXiv:1606.03635 [FT, via ar5iv, read 2026-11-30]
- **Thm 1.6:** ‖2^k 3^ℓ‖ = 2k + 3ℓ for k ≤ 48, ℓ arbitrary, (k, ℓ) ≠ (0, 0).
  - This is a computer-assisted *proof*: run Algorithm 10 with k = 48, which gives K(2^48) = 0, so 2^48 is stable with ‖2^48‖_st = 96.
  - **Cost:** "about 20 hours on the author's laptop computer". "Increasing k by one seems to approximately double the run time." The author conjectures O(2^k), compared with O(2^{1.231k}) for older methods.
- **Thms 1.2 and 1.5:** for every n there is K with 3^K n stable. K(n), ‖n‖_st and the set of stable numbers are computable.
- **Thm 8.1:** δ(n) < 12δ(2) ⇒ n stable. 107 is the smallest unstable n > 1.
- **Empirical observations:** about 3% of numbers are unstable; n = 4721323 has ‖3n‖ < ‖n‖; no n was found with K(n) ≥ 3 and Δ(n) ≥ 3.
- **Method:** covering sets of low-defect polynomials, built level by level with step α = δ(2) (Algorithms 1–5); truncation is essential ("truncation-free variants too slow").
- **Open questions:**
  - Q2.4: complexity of Algorithms 8–10.
  - Q2.5: density of unstable numbers; is K(n) bounded, or Δ(n) bounded?
  - Q2.7, Q2.8: complexity of computing these quantities.
  - Is ‖n‖ ~ 3 log₃ n?
- **Attribution of the lower bound:** it "can be deduced from" Mahler–Popken and "was explicitly proved by" Selfridge.

### Altman 2016, *Representing numbers of bounded defect*. TCS 652, 64–85, arXiv:1603.06122 [ABS]
- "Truncated" low-defect polynomials represent *exactly* the numbers with δ below a given bound.

### Altman 2013, *Integer complexity and well-ordering*. arXiv:1310.2894 [SEC]
- The set of defects is well-ordered with order type ω^ω. The defects below k have order type ω^k.

### Altman 2018, *The integer defect*. arXiv:1804.07446 [SEC]
- Defines the integer defect D(n) = ‖n‖ − L(n), where L(n) is defined in the paper (not yet read). D(n) relates to the position of δ(n) in the well-order.

### Altman & Arias de Reyna 2021 (v6 Oct 2025), *Stability and self-similarity*. arXiv:2111.00671 [ABS]
- The closure of the derived set of defects equals the closure of the set of defects plus 1 (self-similarity).
- The values of "substantial low-defect polynomials" at powers of 3 usually attain the "naïve upper bound".
- ‖b(a·3^k+1)·3^ℓ‖ equals the naïve bound for all large k, under conditions on a and b.
- The abstract says the paper resolves earlier conjectures of Arias de Reyna.

### Iraids et al. 2012, arXiv:1203.6462 [ABS]
- ‖n‖ was computed for n ≤ 10¹². The paper draws experimental observations, one of which would imply infinitely many Sophie Germain primes.
- [SEC via He 2023] The paper conjectures ‖2^i 3^j 5^k‖ = 2i + 3j + 5k for k ≤ 5.
- [SEC via Cordwell] ‖2^a 3^b‖ = 2a + 3b was checked for 2^a 3^b < 10¹².

### Čerņenoks et al. 2014, *Results II*. arXiv:1409.0446 [ABS]
- The logarithmic complexity ‖n‖/log₃ n ranges over [3, 4.755], and the structure of that range is poorly understood.
- Links the problem to the base-3 digits of 2ⁿ, which look "almost random".

### Arias de Reyna & van de Lune 2014, arXiv:1404.2183 [ABS]
- Algorithms computing all n ≤ N in O(N^α) time, α ≈ 1.230175, with O(N log log N) space.
- Gives a space-improved version of Fuller's algorithm.

### Cordwell et al. 2017, arXiv:1706.08424 [ABS + parts FT]
- Exponent improved to O(N^1.222911236).
- Sec 3.3: in an optimal split n = a + (n−a) with ‖n‖ = c log₃ n, it suffices to check a ≤ 2n^{c/3−1}.
- ‖n‖ ≤ 3.620 log₃ n for almost all n (as quoted by He 2023).

### Zelinsky 2022, *Upper bounds on integer complexity*. arXiv:2211.02995 [ABS + partial FT, read 2026-11-30]
- **Method:** "base-switching" reducing paths with gadgets. These give inequalities in the valuations v_p(n+1) for p ≤ 19, and v₂ ≥ 35 etc. at the extremal α. A direct check covers n < 2·10⁶ (Lemma 6).
- **Improving the constant:** the paper mentions a p = 97 gadget and larger valuations as possibilities.
- **Conj. 2:** ‖n‖/log n ≤ 26/log 1439, with equality only at n = 1439.
- **The first non-trivial upper bound valid for all n:** ‖n‖ ≤ (41 / ln 55296) ln n for n > 1. He 2023 restates this as ≤ 4.125 log₃ n. The trivial bound is 3 log₂ n ≈ 4.755 log₃ n.
- Earlier bounds hold only for almost all n.

### He 2023, *Improved algorithms for integer complexity*. arXiv:2308.10301 [ABS + parts FT]
- Thm 6: computes all n ≤ N in O(N polylog N) time.
- Thms 7–8: computes a single n in O(n^{0.6154}) time.
- The smaller summand of an optimal split is ≤ n^ℓ with ℓ ≤ 0.3749.
- **App. A.1:** "We searched for all integers 2^i ≤ 2^126 ≈ 10^38, and all 2^i 3^j 5^k ≤ 10^36 (k ≤ 5). … no counterexample was found." This attributes the f(2^i) = 2i conjecture to Rawsthorne.
- Open problems: a tighter upper bound α₀ (can it be 3 + ε?); polylog-time computation of f(n); hardness results.

### Zhang 2024, *The 2-complexity of even positive integers*. INTEGERS 24 (2024) A109; arXiv:2411.19364 v1 [FT statements, via arXiv HTML, read 2026-11-30]
- **Definition:** ‖n‖_ℓ for n ∈ ℓℤ⁺ is the least number of copies of ℓ needed, using + and ×.
- **Prop 1:** log_ℓ n ≤ ‖n‖_ℓ ≤ ℓ log_ℓ n − 1.
- **Thm 1** (Prop 3 + Prop 4): with m = ⌈log₂ n⌉ − 1,
  - ‖n‖₂ = m+1 iff n = 2^m + 2^t (1 ≤ t ≤ m);
  - ‖n‖₂ = m+2 iff n has form (a), (b), (c) or (d), each a sum of at most 4 powers of 2.

  **Reproduced for every even n ≤ 2^17.**
- **Cor 4:** if n is in neither class, then ‖n‖₂ ≥ log₂ n + 2.
- **Thm 2** (Props 5, 6):
  - ‖2^m 6^r‖₂ = m+3r for r ≤ 7, and lies in [m+3r−1, m+3r] for r = 8, 9;
  - ‖2^m 10^r‖₂ = m+4r for r ≤ 4, and lies in [m+19, m+20] for r = 5.

  The lower bounds come from Cor. 4, a single binary-weight step.
- **Conj. 2:** ‖2^m 6^r‖₂ = m+3r and ‖2^m 10^r‖₂ = m+4r for all m ≥ 0, r ≥ 1. The paper says it "may well be entirely wrong for large r". **We disprove it: AX-IC-0005.**
- **Questions 1–5:**
  - Q1: bounds;
  - Q2: ‖(2l)^r‖_l and ‖(3l)^r‖_l;
  - Q3: stability set A_l;
  - Q4: ‖2^m(2^u+2)^r‖₂ = m+(u+1)r?
  - Q5: substituting 2 for 1 in optimal 1-expressions.

### Campbell 2024, *A binary version of the Mahler–Popken complexity function*. INTEGERS 24 A94, arXiv:2403.20073 (Zbl 1571.11017) [zbMATH review read]
- Defines ‖n‖_m using any of the numbers 1..m, also written **‖n‖₂**. This is a *different* function from Zhang's ‖n‖₂, and zbMATH's reviewer (Zelinsky) notes the notation clash.
- Results: log₂ n ≤ ‖n‖₂ ≤ ⌊log₂ n⌋ + v₂(n) − 1, with a connection to addition chains.

### Konyagin & Oganesyan 2026, *Upper and lower estimates for integer complexity*. arXiv:2603.20876 (v2, Apr 2026) [ABS]
- ‖n‖ ≤ C_avg log n + o(log n) with C_avg ≈ 3.236 (the abstract's normalization is to be checked).
- ‖n‖ ≥ 3.06 log₃ n for almost all n, described as the first nontrivial almost-all lower bound.
- **Missed in the first survey**; it changes the status of OP-3/OP-4.

### Amano 2022, *Integer complexity and mixed binary-ternary representation*. ISAAC 2022, LIPIcs 248, Art. 29 [zbMATH summary read]
- Studies Horner-type expressions built on mixed base-2/base-3 digits.

### Zelinsky's zbMATH review of Zhang (Zbl 1572.11017) [read]
- Notes ‖5^6‖ = 29 because 5^6 − 1 has many small prime factors. This is the classical prior art for the mechanism behind AX-IC-0005.

### Related non-peer-reviewed work (third-party, AI-assisted; read 2026-11-30)
- **facebookresearch/atlas-lean** (GitHub) formalizes parts of Zhang 2024 in Lean:
  - merged PRs #8828, #10970, #10820, #10040, #11786 (bounds, Prop 3, Cor 3);
  - "wanted" statements `complexityL_two_pow_mul_six_pow_eq` (r ≤ 7), `…six_pow_bounds` (r = 8, 9) and `…ten_pow_five_bounds`;
  - PR #13699 (open, 2026-11-30) proves the r = 5 *bounds*.

  None of this determines the open values or addresses Conj. 2.
- **the-omega-institute/trureturing #19862** (closed 2026-10-30) gives an informal AI-generated argument answering Zhang Q3, which it labels "Proved". It reports no independent review. **Not verified by us.**

### Shriver 2015, arXiv:1511.07842 [SEC]
- Uses Markov chain analysis. Gets ≤ 3.52 log₃ n on a set of logarithmic density one (credited to D. Bevan).

### Guy 1986, *Some suspiciously simple sequences*. Amer. Math. Monthly 93 [SEC]
- The source of the 2^a 3^k question, according to Altman–Zelinsky.

### Mahler & Popken 1953 [SEC]
- The original implicit formulation of the problem.

### OEIS: A005245 (C(n)), A005520 (smallest n with C(n) = k), A000792 (E(k))
- b-files are in `data/external/`. A005245 notes Fuller's 2008 counterexample p = 353942783 to Guy's question whether ‖p‖ = ‖p−1‖ + 1 for primes.

---

## Formal mathematics
- One search (2026-11-30) found **no** Lean, Coq or Isabelle formalization of integer complexity. Mathlib has no definition of it. This is a single search and should not be read as an exhaustive negative.

## Gaps in this survey (to do)
1. ~~Altman 2018 full text~~ (done 2026-11-30). ~~Zhang 2024 statements~~ (done). Zelinsky 2022: method summarized; the final assembly step is unread.
2. Zhang 2024: read the full *proofs* of Props 4–6 (we used only the statements).
3. The published INTEGERS version of Zhang (A109): check whether any statement differs from arXiv v1.
4. Altman 2013 and 2018 (integer defect): verify the metadata and the stated open questions.
5. Look for any 2024–2026 progress on ‖2^a 3^k‖ beyond a ≤ 48 (none found so far).


## Addition chains (added 2026-12-01)
- **[FT] E. G. Thurber, The Scholz–Brauer problem on addition chains, Pacific J. Math. 49 (1973) 229–242, doi:10.2140/pjm.1973.49.229.** Read in full via the msp.org PDF and text extraction on 2026-12-01.
  - The conjecture "ν(n) ≥ 2^m + 1 ⇒ ℓ(n) ≥ λ(n) + m + 1" is stated as equivalent to one by Stolarsky (Canad. J. Math. 21 (1969) 675–683).
  - The cases m = 0, 1, 2 are in Knuth, TAOCP vol. 2 (1969) pp. 398–422, with m = 2 being part of Knuth's Theorem C.
  - The abstract proves ν(n) ≥ 9 ⇒ ℓ(n) ≥ λ(n) + 4. This is the case m = 3 of the conjecture ν(n) ≥ 2^m + 1 ⇒ ℓ(n) ≥ λ(n) + m + 1.
  - The abstract reports m = 0, 1, 2 as previously established.
  - The open-access PDF is listed on msp.org but has not been read.
- **[FT] J.-M. De Koninck, N. Doyon, W. Verreault, On the minimal length of addition chains, arXiv:2504.07332 (2025).**
  - Read via text extraction. It states Schönhage's bound ℓ(n) ≥ log₂ n + log₂ ν(n) − 2.13 and Thurber's ν ≥ 9 result.
- **[SEC] A. Schönhage, A lower bound for the length of addition chains, Theoret. Comput. Sci. 1 (1975) 1–12.** Known only via De Koninck–Doyon–Verreault; ScienceDirect returned 403.
- **[SEC] E. G. Thurber, Efficient generation of minimal length addition chains, SIAM J. Comput. 28 (1999) 1247–1263.** Known via a search summary only: the conjecture is established for m ≤ 3 and checked for n ≤ 327,678.
- **Relevance:**
  - ℓ(n) ≤ ‖n‖₂ (AX-IC-0009) transfers these results to 2-complexity.
  - Zhang's Corollaries 2 and 4 follow from the m = 1, 2 cases.
  - Our AX-IC-0008 follows from Thurber's conjecture.
