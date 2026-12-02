# Conjecture registry

Allowed statuses: Proposed · Under investigation · Computationally supported · Disproved ·
Informally proved, pending review · Formally verified · Previously established · Withdrawn.

A conjecture checked over a finite range is still unproven in general, unless a rigorous
reduction shows that the finite check suffices.

---

## AX-IC-0001: the powers-of-two conjecture (anchor)
- **Statement:** for every integer n ≥ 1, C(2ⁿ) = 2n. This is the case k = 0 of OP-1.
- **Proposed:** literature (Guy 1986 attributes the question to Selfridge; He 2023 attributes the conjecture to Rawsthorne). Registered 2026-11-30.
- **Motivation:** 2ⁿ = (1+1)ⁿ gives C(2ⁿ) ≤ 2n. Equality would mean that no representation does better than repeated doubling. A proof would also give a lower bound on stable complexity (see the sniffnoy summary, [SEC]).
- **Evidence:**
  - Proved for n ≤ 48: Altman 2018, Thm 1.6 [FT]. This is a computer-assisted proof via Algorithm 10 (2⁴⁸ is stable).
  - No counterexample for 2ⁿ ≤ 2^126 (He 2023, App. A.1). He describes the search as an exact computation with lower-bound pruning, but does not state it as a theorem.
  - Our table confirms it for 2ⁿ ≤ 10⁸, that is n ≤ 26. This adds nothing new.
- **Tested domain (ours):** n ≤ 26.
- **Counterexample search (ours):** none beyond the table.
- **Dependencies:** ER-1, ER-2.
- **Status:** **Previously established for n ≤ 48** (and probably, though not formally claimed, for n ≤ 126); **open in general.**
- **Assessment (2026-11-30):** extending the proved range is not a good use of this hardware.
  - Altman's k = 48 run took about 20 h on a laptop, and each +1 in k roughly doubles the time. With his algorithm, k = 60 would take on the order of years.
  - For pure powers of 2, He's search already goes far beyond 48.
  - The anchor is kept, but it is not an active direction (see roadmap reassessment).
- **Next action:** none active.

## AX-IC-0002: the 3-smooth conjecture
- **Statement:** for all a, k ≥ 0 with a + k ≥ 1, C(2^a 3^k) = 2a + 3k.
- **Status:** previously established for a ≤ 48 and all k (Altman 2018, Thm 1.6 [FT]); open in general.
- **Tested domain (ours):** 2^a 3^k ≤ 10⁸ (243 values; all agree).
- **Next action:** none active (see AX-IC-0001 assessment).

## AX-IC-0003: pruning slack (observation; *not* yet a precise conjecture)
- **Observation (2026-11-30):** we tightened the exact pruning condition in
  `complexity_pruned` from `lb[a] + lb[⌈n/2⌉] < best` to `< best − 1`. The values of C(n) for n ≤ 10⁴ did not change. Tightening by 2 or 3 does change them.
- **Proposed statement to test:** for every n ≥ 2 whose C(n) is attained only by additive splits, *some* optimal split n = a + b with a ≤ b satisfies lb(a) + lb(⌈n/2⌉) ≤ C(n) − 2. This is sufficient for the tightened pruning to be exact, because lb is monotone and best ≥ C(n) throughout the scan. It is not known to be necessary.
- **Status:** Proposed. The evidence is weak: the test covers only n ≤ 10⁴, and only indirectly through the mutation run.
- **Significance:** low by itself. It may be a corollary of known solidity results (Altman–Zelinsky "solid" addends). Do not pursue beyond a cheap check.
- **Next action:** measure it directly to 10⁸ in C++, then compare with Altman–Zelinsky §4.

## AX-IC-0004: exact 2-complexity of 2^m·6^r (r ≤ 9) and 2^m·10^r (r ≤ 5)
- **Statement:** Let p be an odd prime and c = ‖2p‖₂ − 1. Define L_p(r) by: ‖2^s p^r‖₂ ≥ s + cr for all s ≥ 1. Then L₃(r) holds for r ≤ 9 and L₅(r) holds for r ≤ 5. Hence, for all m ≥ 0:
  - ‖2^m 6^r‖₂ = m + 3r for 1 ≤ r ≤ 9;
  - ‖2^m 10^r‖₂ = m + 4r for 1 ≤ r ≤ 5.
- **Proposed / proved:** 2026-11-30.
- **Motivation:** Zhang (2024, Thm 2) proved these values only for r ≤ 7 and r ≤ 4. For r = 8, 9 and r = 5 he gave bounds differing by 1. Zhang's lower bound is a single binary-weight step (Cor. 4). Ours adds an induction over the factorization structure.
- **Proof:** `proofs/informal/AX-IC-0004_0005_two_complexity.md` §2. Every finite case is machine-checked (`verification/check_ax_ic_0004.py`).
- **Dependencies:** Zhang Thm 1 (level ≤ 2 ⇒ binary weight ≤ 4; level 1 ⇒ weight ≤ 2), and the elementary facts F1–F3, F5.
- **Falsification:** the exact table to 2·10⁸ shows no violation in range. L₃(16) and L₅(10), L₅(11) fail numerically, just outside the proved range, so the theorem's boundary is real.
- **Status:** **Formally verified, conditional on Zhang's Corollary 4** (Lean: `C2_two_pow_mul_six_pow_cor4`, `C2_two_pow_mul_ten_pow_cor4`). Zhang's Cor 2 was formally re-proved (`zhangCor2_holds`). Awaiting expert review.
  - The Cor 4 hypothesis was checked numerically for every even n ≤ 2·10⁹, with 0 violations.
- **Novelty:** not found in the sources reviewed (Zhang v1; atlas-lean wanted statements and PR #13699; trureturing #19862; web search).
- **Next action:**
  - Lean formalization, with Zhang Thm 1 as an explicit hypothesis.
  - Independent review.

## AX-IC-0005: Zhang's Conjecture 2 is false
- **Statement (Zhang, Conj. 2):** ‖2^m 6^r‖₂ = m + 3r and ‖2^m 10^r‖₂ = m + 4r for all m ≥ 0 and r ≥ 1.
- **Result:**
  - ‖2^m 6^r‖₂ ≤ m + 3r − 1 for all r ≥ 16 and m ≥ 0.
  - ‖2^m 10^r‖₂ ≤ m + 4r − 1 for all r ≥ 10 and m ≥ 0.
  - lim ‖6^r‖₂/r ≤ 47/16, and lim ‖10^r‖₂/r ≤ 39/10.
- **Certificates:** explicit expressions in `results/AX-IC-0005-certificates.json`:
  - 6^16 with 47 twos;
  - 10^10 with 39 twos.

  They are verified by the self-contained `verification/verify_certificates.py`.
- **Mechanism:** 2·3^16 = 2 + 2(3^16 − 1), using the cyclotomic factorization of 3^16 − 1.
- **Status:** **Disproved, and formally verified** in Lean, unconditionally (`zhang_conj2_six_false`, `zhang_conj2_ten_false`).
- **Asymptotics:** lim ‖6^r‖₂/r ≤ 139/48 and lim ‖10^r‖₂/r ≤ 19/5 (`AxiomIC/Two/Asymptotic.lean`).
- **Novelty:** as for AX-IC-0004.

## AX-IC-0006: the remaining gap in Conjecture 2
- **Question:** does ‖2^m 6^r‖₂ = m + 3r hold for all m when 10 ≤ r ≤ 15? Does ‖2^m 10^r‖₂ = m + 4r hold for all m when 6 ≤ r ≤ 9? What is the least r at which each fails?
- **Evidence:** exact table to 2·10⁹ shows no deficit for 6^r with r ≤ 15, or 10^r with r ≤ 9. Coverage is m ≤ 5 for r = 10 and m ≤ 2 for r = 11, and nothing for r ≥ 12 (6^r).
  - The heuristic search found no saving below r = 16 either: for 2·3^19 it gives exactly the conjectured value 39.
- **Obstacles:**
  - Lower bounds need a level-3 classification. Level 3 contains odd parts of binary weight up to 8, and w(3^10 − 1) = 8, so a weight criterion alone fails.
  - Upper bounds need a better construction, for example a structured search over the 2 + 2(p^r − 1) pattern for larger s.
- **Status:** Proposed (open question). **Partially resolved (session 5):** the least failing r is in [13, 16] (6^r) and [8, 10] (10^r), unconditionally. Lean: `C2_two_pow_mul_six_pow_eq_r12`, `…ten…_r7`; Cor 4 is proved (`zhangCor4_holds`).

## AX-IC-0007: asymptotic constants of 2-complexity along powers
- **Question:** what are λ₆ := lim ‖6^r‖₂/r and λ₁₀ := lim ‖10^r‖₂/r? Is λ₆ = log₂ 6?
- **Known:**
  - log₂ 6 ≤ λ₆ ≤ 139/48 ≈ 2.8958;
  - log₂ 10 ≤ λ₁₀ ≤ 19/5 (proved; certificates in Lean).
- **Evidence:** the heuristic search shows deficits growing with r (2·3^40: −4; 2·3^64: −6 with a limited search budget).
- **Status:** Proposed (open question). No conjecture about the exact value yet.

## AX-IC-0008: binary weight is bounded by 2^level (2-complexity)
- **Statement:** for every even n ≥ 2, wt(n) ≤ 2^(‖n‖₂ − M(n)), where M(n) = ⌈log₂ n⌉ − 1. Equivalently ‖n‖₂ ≥ ⌈log₂ n⌉ − 1 + ⌈log₂ wt(n)⌉.
- **Proposed:** 2026-11-30 (session 5).
- **Motivation:** the level-1 and level-2 cases are exactly Zhang's Corollaries 2 and 4, both now formally proved. Level-3 enumeration (k ≤ 24 leaves) shows maximum weight 8.
- **Evidence:**
  - *Exact table,* all even n ≤ 10⁸ (5·10⁷ numbers): **0 violations.**
  - *Extended 2026-12-01:* all even n ≤ 2·10⁹: **0 violations** (`results/2026-12-01-ax-ic-0008-to-2e9.md`).
  - *Tightness:* the maximum weight at levels 1, 2, 3, 4 is exactly 2, 4, 8, 16. At levels ≥ 5 the range is too small for tightness.
- **Proven cases:** level ≤ 2 (`zhangCor2_holds`, `zhangCor4_holds`).
- **Analogy and context:**
  - For addition chains, Schönhage (TCS 1 (1975) 1–12) proved ℓ(n) ≥ log₂ n + log₂ ν(n) − 2.13. This is from secondary sources that agree; the original was not accessed.
  - A constant-free version for chains is listed as open on Flammenkamp's addition-chain page.
  - The 2-complexity statement here has exact ceilings and no additive constant.
- **Failed proof attempt:** naive induction via wt(xy) ≤ wt(x)·wt(y) and ⌈log₂ xy⌉ ≤ ⌈log₂ x⌉ + ⌈log₂ y⌉ loses a factor of 2 in the product step. Example: 11·11 = 121 has weight 5 > 9/2. Finer structural information, such as a level-k classification, seems necessary.
- **Status:** Computationally supported (even n ≤ 2·10⁹). **Not original as a conjecture** (2026-12-01).
- **Relation to Thurber's conjecture:**
  - Thurber's conjecture ([Thu73], abstract read) says ν(n) ≥ 2^m + 1 ⇒ ℓ(n) ≥ λ(n) + m + 1.
  - Via AX-IC-0009 it implies AX-IC-0008. AX-IC-0008 is the formula-restricted, weaker form.
- **Known cases, via ℓ ≤ ‖n‖₂:**
  - The cases m ≤ 3 are proved: m = 0, 1, 2 are reported as established, and m = 3 by Thurber 1973.
  - So AX-IC-0008 holds at levels ≤ 3, conditional on those published results, which we have not formalized.
  - The level-1 and level-2 cases are also Zhang's Corollaries 2 and 4, which we have formalized.
- **Range of earlier checks:** Thurber's conjecture is reported checked for n ≤ 327,678 (Thurber 1999, [SEC]). Our 2·10⁹ check covers only the weaker 2-complexity statement.
- **Open case:** levels ≥ 4 remain open. They would be the first open case of Thurber's conjecture (m = 4) restricted to formulas.
- **Partial results (2026-12-01):**
  - Up to a factor of 4.38 it holds for all even n, conditional on Schönhage [SEC], via AX-IC-0009.
  - It is implied by the constant-free addition-chain conjecture ℓ(n) ≥ λ(n) + log₂ ν(n) ([SEC]).
- **Next action:**
  - test to 2·10⁹ once there is disk space;
  - search for literature on weight lower bounds for formula or tree complexity with constants;
  - attempt a level-3 classification.

## AX-IC-0009: ℓ(n) ≤ ‖n‖₂ (addition chains versus 2-complexity)
- **Statement:** for every even n ≥ 2, the shortest addition-chain length satisfies ℓ(n) ≤ ‖n‖₂.
- **Status:** Formally verified (`chainLen_le_C2`, standard axioms only). The proof is in `proofs/informal/chain_bound.md`.
- **Consequence (conditional on Schönhage 1975, [SEC]):** wt(n) < 2^(level(n) + 2.13) for all even n, which is AX-IC-0008 up to a factor of 4.38.
- **Also:** the constant-free chain conjecture ([SEC], Flammenkamp) implies AX-IC-0008.
- **Originality:** probably folklore; not claimed as new.

- **AX-IC-0006 update (2026-12-01):** conditional on Thurber 1973 (T3: wt ≥ 9 ⇒ level ≥ 4), the exact values extend to 6^r for r ≤ 14 and 10^r for r ≤ 8. This is formally verified in Lean, with Thurber's theorem as an explicit hypothesis (`C2_two_pow_mul_six_pow_eq_r14`, `C2_two_pow_mul_ten_pow_eq_r8`). The method stops at Λ = 5, which would need the open case m = 4 of Thurber's conjecture, or a level-4 analysis.

## AX-IC-0010: level-3 shape classification
- **Status update (2026-12-02):** **computer-assisted proof** (`proofs/informal/level3_classification.md`). It is exact-arithmetic Python plus sympy, not formalized, and self-reviewed only, so independent review is needed. Consequences: T3 (wt ≥ 9 ⇒ level ≥ 4) without Thurber, and AX-IC-0011 at L = 3.
- **Statement:** an even n has level(n) ≤ 3 iff n has an expression of one of the 15 shapes in `results/2026-12-01-level3-data.md` (or a level ≤ 2 form) using at most M(n) + 3 twos. Here each P is a product of k ≥ 1 twos.
- **Proposed:** 2026-12-01. Status: **Computationally supported** (n ≤ 2·10⁹; the shape list saturates by n = 36,720).
  - A bounded closure check of the induction step finds 0 failures in 127,969 combinations, with values up to about 2^60, and passes a mutation test.
  - The same method reproduces Zhang's level-2 forms exactly.
  - **Proved (computer-assisted, exact):** every valid shape instance, for all exponents, has weight ≤ 8, and validity is determined by finitely many patterns (`level3_patterns_rigorous.py`). So AX-IC-0010 ⇒ T3; only completeness remains.
- **The "if" direction is trivial**, since an expression is an upper bound. The content is the "only if" direction.
- **Why it matters:**
  - Together with explicit exponent constraints, it would be the level-3 analogue of Zhang's Theorem 1.
  - It would give wt ≤ 8 at level 3 directly (T3 without Thurber). That would make the exact values for 6^r (r ≤ 14) and 10^r (r ≤ 8) unconditional.
- **Exponent analysis (2026-12-01):** 5 shapes are free families. 10 are "carry" families, each a finite union of small-exponent patterns (thresholds 4–9). Every valid tuple has weight ≤ 8 (checked to exponent 16).
- **Next:**
  1. Done: exponent constraints (`experiments/python/level3_constraints.py`).
  2. Attempt the proof along the lines of Level2Class.lean (band invariant).

## AX-IC-0011: level controls the distance below the next power of 2
- **Statement:** if n is even, not a power of 2, and level(n) ≤ L, then n ≤ 2^(M(n)+1)·(1 − 2^(−2^L)). Equality holds iff n = 2^j(2^(2^L) − 1).
- **Proposed:** 2026-12-01. **Status:** Formally verified for L = 1, 2 (`mantissa_level1`, `mantissa_level2`, from Zhang's Theorem 1). **L = 3: computer-assisted proof** via AX-IC-0010 (2026-12-02): the maximum mantissa over all valid shape instances is exactly 255/128, by the r-polynomial regions method. Computationally supported for L = 3, 4 (n ≤ 2·10⁹, where the extremal cases are attained exactly). L = 5 is outside the range.
- **Why it matters:**
  - It controls carries in products, which are the crux of a direct proof of T3, and of AX-IC-0008 more generally.
  - It is a "mantissa analogue" of AX-IC-0008: the number 1^w0^k (w ones) violates it at level L exactly when w > 2^L.
- **Proof ideas:**
  - L ≤ 2 should follow from Zhang's forms; this is a formalizable next step.
  - The general case needs a Diophantine-type control: how well can level-L numbers approximate 2/m(a)?
- **Originality:** not checked. An addition-chain analogue (numbers with L small steps) may exist in the literature.
