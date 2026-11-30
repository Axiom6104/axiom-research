# Research roadmap and direction portfolio

Initial version, 2026-11-30. The scores are research judgments made after a first-pass
literature review. They are **not** probabilities. Several inputs are provisional
because key papers have been read only at abstract level (see `literature/README.md`).

Weights: significance S 25%, research gap G 25%, tractability T 20%, computational
feasibility F 15%, formal-verification feasibility V 10%, generalization X 5%.
Each criterion is scored 0–10.

## Ranked portfolio

| Rank | ID | Direction | S | G | T | F | V | X | Score |
|---|---|---|---|---|---|---|---|---|---|
| 1 | RD-2 | Lean 4 formalization of the foundations: expression semantics, the recurrence, the E(k)/Selfridge bound, and certified small cases | 4 | 8 | 8 | 9 | 10 | 5 | **7.20** |
| 2 | RD-6 | Zhang's 2-complexity / ℓ-complexity open questions | 3 | 7 | 8 | 9 | 7 | 5 | **6.40** |
| 3 | RD-1 | Re-implement the defect-classification machinery and extend the rigorous range of C(2^a 3^k) = 2a+3k beyond a ≤ 48 | 6 | 7 | 6 | 7 | 4 | 6 | **6.20** |
| 4 | RD-12 | Direct attack on C(2ⁿ) = 2n in general | 10 | 10 | 1 | 2 | 2 | 8 | **6.10** |
| 5 | RD-5 | Improve Zelinsky's all-n upper-bound constant with a larger computer-assisted case analysis | 7 | 7 | 5 | 6 | 3 | 5 | **5.95** |
| 6 | RD-4 | Iraids conjecture C(2^i 3^j 5^k) = 2i+3j+5k (k ≤ 5): rigorous bounded ranges | 5 | 7 | 6 | 7 | 4 | 5 | **5.90** |
| 7 | RD-7 | Structure of optimal additive splits; tighter exact bounds on the smaller summand | 5 | 5 | 5 | 9 | 6 | 5 | **5.70** |
| 8 | RD-8 | Explicit bounds on the stabilization exponent K(n) in terms of δ(n) | 6 | 6 | 4 | 6 | 3 | 6 | **5.30** |
| 9 | RD-9 | Guy's prime question: structure and density of primes with C(p) < C(p−1)+1 | 3 | 5 | 7 | 8 | 2 | 3 | **4.95** |
| 10 | RD-11 | Relationship to addition chains / straight-line programs (complexity when subexpressions may be reused) | 4 | 5 | 5 | 7 | 4 | 5 | **4.95** |
| 11 | RD-10 | Asymptotics: limsup C(n)/log₃ n and the distribution of defects | 7 | 6 | 2 | 5 | 2 | 6 | **4.90** |
| 12 | RD-3 | Push the finite check of C(2ⁿ) = 2n beyond 2^126 | 3 | 5 | 4 | 2 | 2 | 2 | **3.40** |

Score = 0.25S + 0.25G + 0.20T + 0.15F + 0.10V + 0.05X.

**Caveat on the rubric.** RD-12 ranks 4th only because significance and gap carry half
the weight. With tractability 1 it is not a sensible primary direction, and the
directive explicitly warns against an ambitious, incorrect "breakthrough". RD-2 ranks
1st, but it is a **formalization** contribution, not new mathematics, and the directive
says not to choose a direction just because it is easy to formalize.

## Justifications (condensed)

- **RD-2 (Lean foundations).**
  - *Why it matters:* no formalization of integer complexity was found in one search. A faithful one would make later results checkable, and the E(k) theorem is classical and non-trivial.
  - *Smallest subproblem:* define `Expr`, `val`, `ones`, and C; prove the recurrence and C(n) ≤ n.
  - *Obstacles:* the Lean toolchain and Mathlib are not installed (they need approval and several GB of disk); proving the E(k) maximality bound needs a careful induction.
  - *Originality:* engineering/formalization only.
- **RD-6 (2-complexity).**
  - *Why it matters:* Zhang's paper is recent (2024, to appear in INTEGERS) and raises explicit questions; few people have looked at them. Elementary methods and our engine adapt easily.
  - *Weakness:* lower significance.
  - *Provisional:* the paper has not been read, so G and T may move a lot.
- **RD-1 (extend the a ≤ 48 range).**
  - *Why it matters:* it directly advances the anchor conjecture with rigorous (computer-assisted) proofs.
  - *Gap:* Altman–Zelinsky say explicitly that more computation extends the range, and Altman reached a = 48.
  - *Smallest subproblem:* independently reproduce Thm 5.1 (δ < 12δ(2)) and then Thm 1.7 (a ≤ 21).
  - *Obstacles:* the number of families grows quickly with the defect threshold aδ(2); we have not read Altman's algorithm. Moving from 48 to (say) 60 is an incremental result.
  - *Reuse:* the same engine serves RD-4, RD-8 and RD-12.
- **RD-12 (the full conjecture).**
  - *Obstacle:* δ(2ⁿ) = nδ(2) grows without bound, so the defect-classification method needs ever larger, ever more complex classifications. No known structural mechanism forces products of 2s to be optimal.
  - *Plan:* keep it as the anchor, but don't make it the active direction.
- **RD-5 (all-n upper bound).**
  - *Why it matters:* an improved constant would be a genuine new bound, and He lists it as an open problem.
  - *Provisional:* we have not read Zelinsky's method, so T is a guess.
- **RD-4 (Iraids, with 5s).**
  - *Why it matters:* a natural sibling of RD-1 that reuses the same engine.
  - *Provisional:* whether Altman's later work already covers it is unknown.
- **RD-7 (additive splits).**
  - *Why it matters:* cheap to compute, and it might yield a reusable lemma (see AX-IC-0003).
  - *Risk:* it may already follow from known "solid number" results.
- **RD-8 (stabilization bounds).**
  - *Why it matters:* a natural question about stability.
  - *Provisional:* we have not checked whether it is open.
- **RD-9 (Guy's prime question).**
  - *Weakness:* mostly computational statistics; low formal value.
- **RD-11 (addition chains).**
  - *Weakness:* the connection is loose, and the literature has not been surveyed.
- **RD-10 (asymptotics).**
  - *Weakness:* deep and hard; numerical evidence would not settle anything.
- **RD-3 (larger finite check).**
  - *Weakness:* infeasible on this hardware (He's single-n algorithm at 2^126 is far beyond our resources), and it adds only finite evidence.

## Recommendation

**Primary: RD-1 (the defect-classification engine), with RD-2 as its formal companion.**

- **Why RD-1:** it is the strongest *tractable* line that produces genuine mathematics (rigorous theorems about the anchor conjecture), and it builds reusable infrastructure for RD-4, RD-8 and RD-12. Its first stages are concrete, and our validated table (n ≤ 10⁸) gives an oracle to test against.
- **Why RD-2 runs alongside:** it de-risks every later claim, and it is a legitimate (clearly labelled) formalization contribution.
- **Before committing further to RD-1:** read Altman 2018 in full. If the bottleneck is fundamental, re-rank RD-6 and RD-5 above it.

## First concrete question / lemma

1. **Lemma (PO-1):** for k ≥ 2, the largest n with C(n) ≤ k is E(k) = 3^m, 4·3^(m−1) or 2·3^m, according to k mod 3. This gives the Selfridge bound C(n) ≥ 3 log₃ n. Write a full informal proof; it is the first Lean target.
2. **Research question (RD-1, Q1):** what limits Altman's verification to a ≤ 48? Is it the size of the classification at threshold 48δ(2) ≈ 5.1, the running time, or memory? What would a ≤ 60 cost?

## Milestones
- M0 (laboratory initialized): **reached** 2026-11-30.
- M1 (literature mapped): **partially reached.** The first pass is done; the full texts of Altman 2018, Zelinsky 2022 and Zhang 2024 are still outstanding.
- M2 (trusted computational baseline): **reached** 2026-11-30. Validated to n ≤ 10⁸ against OEIS and against Altman–Zelinsky Thm 1.6.
- M3 (definitions formalized): blocked until the Lean toolchain is approved.
- M4–M10: not started.

---

## Reassessment, 2026-11-30 (session 2)

**What changed:**
- **RD-1 is downgraded** (FA-3, F-6).
  - Altman's a ≤ 48 is a computer-assisted proof whose cost doubles with each step in a.
  - He's exact search reaches 2^126 for k = 0.
  - New scores: G 4, T 3, F 3 (S, V, X unchanged), giving **4.25**.
- **RD-6 is upgraded and pursued.** Reading Zhang 2024 in full showed concrete open cases. This produced:
  - **AX-IC-0004:** the exact values for r = 8, 9 and r = 5;
  - **AX-IC-0005:** Conjecture 2 disproved.

**Updated active portfolio:**

| Rank | ID | Direction | Why now |
|---|---|---|---|
| 1 | RD-6a | Lean formalization of AX-IC-0004/0005, with Zhang Thm 1 as an explicit hypothesis (or reusing atlas-lean's formal Prop 3/Cor 3) | Machine-checks the new induction; independent of self-review |
| 2 | RD-6b | Close the gaps: least r in [10, 16] for 6^r and in [6, 10] for 10^r (AX-IC-0006 / OP-8). Structured upper-bound search; level-3 analysis for lower bounds | Precise, open, computational, and directly tied to the disproof |
| 3 | RD-6c | Level-3 classification for 2-complexity (OP-9) | A natural theorem; the main obstacle for RD-6b |
| 4 | RD-6d | Zhang Q2 and Q4 (ℓ-complexity of (2ℓ)^r and (3ℓ)^r; the (2^u+2)^r family): falsify computationally first | Cheap tests; the same certificate technique may refute them |
| 5 | RD-5 | Zelinsky upper bound | Method now understood (base-switching gadgets); heavy |
| — | RD-2 | Lean foundations for integer complexity | PO-1 done; recurrence (PO-2) next, at low priority |

**Recommendation:**
1. Prepare an independent-review packet for AX-IC-0004/0005 (the supervisor decides who reviews).
2. In parallel, run the cheap falsification tests in RD-6d, then RD-6a.
