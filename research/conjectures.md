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
  - Proved for n ≤ 48 (Altman 2018, [ABS]).
  - No counterexample for 2ⁿ ≤ 2^126 (He 2023).
  - Our table confirms it for 2ⁿ ≤ 10⁸, that is n ≤ 26. This adds nothing new.
- **Tested domain (ours):** n ≤ 26.
- **Counterexample search (ours):** none beyond the table.
- **Dependencies:** ER-1, ER-2.
- **Status:** **Previously established for n ≤ 48; open in general.**
- **Next action:** read Altman 2018 and identify why the method stops at a = 48 (RD-1).

## AX-IC-0002: the 3-smooth conjecture
- **Statement:** for all a, k ≥ 0 with a + k ≥ 1, C(2^a 3^k) = 2a + 3k.
- **Status:** previously established for a ≤ 48 and all k (Altman 2018, [ABS]); open in general.
- **Tested domain (ours):** 2^a 3^k ≤ 10⁸ (243 values; all agree).
- **Next action:** as for AX-IC-0001.

## AX-IC-0003: pruning slack (observation; *not* yet a precise conjecture)
- **Observation (2026-11-30):** we tightened the exact pruning condition in
  `complexity_pruned` from `lb[a] + lb[⌈n/2⌉] < best` to `< best − 1`. The values of C(n) for n ≤ 10⁴ did not change. Tightening by 2 or 3 does change them.
- **Proposed statement to test:** for every n ≥ 2 whose C(n) is attained only by additive splits, *some* optimal split n = a + b with a ≤ b satisfies lb(a) + lb(⌈n/2⌉) ≤ C(n) − 2. This is sufficient for the tightened pruning to be exact, because lb is monotone and best ≥ C(n) throughout the scan. It is not known to be necessary.
- **Status:** Proposed. The evidence is weak: the test covers only n ≤ 10⁴, and only indirectly through the mutation run.
- **Significance:** low by itself. It may be a corollary of known solidity results (Altman–Zelinsky "solid" addends). Do not pursue beyond a cheap check.
- **Next action:** measure it directly to 10⁸ in C++, then compare with Altman–Zelinsky §4.
