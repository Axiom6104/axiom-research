# Novelty investigation: AX-IC-0004 and AX-IC-0005

**Date of searches:** 2026-11-30 (all searches below). Raw responses are saved in `research/novelty/raw-2026-11-30/`.

**Discovery timestamps** (git history on `origin/main`, Axiom6104/axiom-research):
- AX-IC-0004/0005 were first committed in `97fd5f4` (2026-11-30, "research: 2-complexity — close Zhang's open cases, disprove Conjecture 2"). Run `git show 97fd5f4 --stat` to see it.
- The Lean formalization is in later commits on the same day; see `git log`.

## Claims under investigation
- **AX-IC-0004.** ‖2^m·6^r‖₂ = m + 3r for 1 ≤ r ≤ 9 and ‖2^m·10^r‖₂ = m + 4r for 1 ≤ r ≤ 5, for all m ≥ 0. This is new for r = 8, 9 (6^r) and r = 5 (10^r).
- **AX-IC-0005.** Zhang's Conjecture 2 is false: ‖6^16‖₂ ≤ 47 and ‖10^10‖₂ ≤ 39. Hence it fails for all r ≥ 16 (6^r) and all r ≥ 10 (10^r), for all m. Also lim ‖6^r‖₂/r ≤ 47/16 and lim ‖10^r‖₂/r ≤ 39/10.

## Sources searched and results
| # | Source | Query / method | Result |
|---|---|---|---|
| 1 | Zhang, arXiv:2411.19364 (only v1, 2024-11-28); INTEGERS 24 A109 | Read the statements of Thm 1, Thm 2, Props 3–6, Cor 2–4, Conj 1–2, Q1–5 (arXiv HTML) | r = 8, 9 and r = 5 are stated as open (bounds only); Conj. 2 is stated, with the remark "may well be entirely wrong for large r" |
| 2 | OpenAlex API | works citing W4405030248 (Zhang) | **0 citing works** |
| 3 | Semantic Scholar API | citations of arXiv:2411.19364 | **0 citations** (`data: []`) |
| 4 | arXiv API | `abs:"integer complexity"`, newest first (to 2026-11) | No paper on 2-complexity after Zhang. New, unrelated: Konyagin–Oganesyan arXiv:2603.20876 (2026) |
| 5 | arXiv API | `"2-complexity"` OR `"l-complexity"` | Only unrelated topology/CS hits |
| 6 | zbMATH Open API | `"integer complexity"` (27 records) | Zhang (Zbl 1572.11017) and Campbell (Zbl 1571.11017). Zelinsky's review of Zhang mentions no follow-up |
| 7 | zbMATH review of Zhang (Zelinsky) | full text | Mentions the classical ‖5^6‖ = 29 (because 5^6 − 1 has many small prime factors). **This is the same mechanism as our certificate** (see "Prior art for the mechanism" below) |
| 8 | GitHub code search | `"2-complexity" Zhang`, `complexityL 6`, `"2411.19364"`, `"Conjecture 2" "2-complexity"`, `"6^16" complexity` | Only one irrelevant cache file (ContextLab/llmXive, a totient project) |
| 9 | GitHub issues/PRs | `2411.19364`, `2-complexity even` | the-omega-institute/trureturing #19862 (Zhang Q3 only); nothing else relevant |
| 10 | facebookresearch/atlas-lean | read `WantedExt/NumberTheory/TwoComplexityWanted.lean`; PRs #8828, #10040, #10820, #10970, #11786, #13699 | Formalizes Zhang's *stated* results and bounds (r ≤ 7 and r ≤ 4 exact; r = 8, 9 and r = 5 as bounds). No exact values beyond Zhang; no mention of Conjecture 2 being false |
| 11 | OEIS | sequence search for ‖2n‖₂ (1, 2, 3, 3, 4, 4, 5, 4, …); text search `"2-complexity"` | No OEIS entry for Zhang's 2-complexity. The only numeric match is A056792 (a different function: ‖2t‖₂ agrees with A056792(t) for t ≤ 29 and first differs at t = 30, i.e. n = 60; checked by computation) |
| 12 | Web search (general and extended) | `Zhang 2-complexity Conjecture 2 counterexample 6^r 10^r`; `"2-complexity" even integers Zhang follow-up` | Only Zhang's paper, the atlas-lean PRs and trureturing #19862 |
| 13 | Related notions checked for terminology overlap | Campbell 2024 (INTEGERS A94, arXiv:2403.20073) | Uses the *same notation* ‖n‖₂ for a **different** function (copies of 1 and 2 are both allowed). Not the same problem; the paper must point this out |

**Not searched (no access):**
- MathSciNet;
- Google Scholar (no API; general web search is used as a proxy);
- the published INTEGERS PDF of Zhang (PDF not machine-readable here). Differences between it and arXiv v1 have not been checked; this is an open action.

## Prior art for the mechanism (important for honest framing)
- The construction behind AX-IC-0005, writing 2·3^16 = 2 + 2(3^16 − 1) and using the cyclotomic factorization of 3^16 − 1, is the 2-complexity analogue of a **well-known** integer-complexity phenomenon: ‖5^6‖ = 29 < 30 = 6‖5‖ because 5^6 − 1 factors into small pieces. This is cited by Zelinsky (zbMATH review; arXiv:2211.02995) and goes back to the integer-complexity literature.
- The *idea* is therefore not new. What appears new is (i) applying it to Zhang's Conjecture 2, and (ii) the resulting counterexamples and asymptotic bounds.

## Assessment
- **AX-IC-0005:** To the best of our knowledge, the counterexamples to Zhang's Conjecture 2 do not appear in the sources reviewed. The certificate is short and could plausibly have been noticed by others without being published.
- **AX-IC-0004:** To the best of our knowledge, the exact values for r = 8, 9 and r = 5 do not appear in the sources reviewed. The proof is a short induction that reuses Zhang's Corollaries 2 and 4.
- **Absence of evidence is not proof of originality.** Unpublished work, MathSciNet-only items and the author's own follow-ups cannot be excluded.
- **Recommended:**
  1. Ask P. Zhang directly whether either result is known (draft letter: `papers/correspondence/`, not sent).
  2. Re-run searches 2–4 and 8–10 immediately before any submission.


## Update 2026-12-01: addition chains
- **AX-IC-0008 (wt ≤ 2^level) is not original.** It follows from Thurber's 1973 conjecture via the elementary bound ℓ(n) ≤ ‖n‖₂.
- **Zhang's Corollaries 2 and 4 already follow** from the classical addition-chain cases m = 1, 2, through the same bound.
  - This does not affect our counterexamples or exact values. It does mean that our "from-scratch" Corollary 4 formalization proves something derivable from older chain theory.
  - The manuscript now says so (Remark 2.3).
- **Action before submission:** search for whether ℓ(n) ≤ ‖n‖ (or ‖n‖₂) and its use for integer complexity appear in the literature (Altman, Zelinsky, Guy).
- **Search, 2026-12-01:** Altman's PhD dissertation (Univ. of Michigan, Deep Blue 2027.42/108986) reportedly has a section titled "Comparison of addition chain complexity and integer complexity". This is [SEC], from a search summary; the PDF could not be fetched because the server returned an HTML page. It very likely contains ℓ(n) ≤ ‖n‖-type inequalities. **Treat Theorem A (ℓ ≤ ‖n‖₂) as presumably known.** Before submission, read that section and cite it in Remark 2.3.

## AX-IC-0011 (max mantissa per level): search 2026-12-01
- **Search:** web search for addition-chain or small-step bounds on how close n can be to a power of 2, and for the extremal family 2^(2^m) − 1.
- **Found:**
  - Work on ℓ(2^n − 1) and the Scholz conjecture: arXiv:2108.07720, Tall arXiv:2302.02143.
  - Distribution results: arXiv:2504.07332.
  - None states a mantissa bound in terms of small steps or level.
- **Assessment:** to the best of our knowledge, AX-IC-0011 does not appear in the sources reviewed.
- **Still to check:**
  - Knuth TAOCP 4.6.3 (small-step theory: Theorem C and the structure of chains with few small steps). This is likely to contain the chain analogue for ≤ 2 small steps.
  - Altman's papers, which may contain integer-complexity analogues.
