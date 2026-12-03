> Exploratory research draft. The arguments below have not been independently verified.

# dcr_b3.py receipt: interpretation (exp 21, execution c248611d, outcome passed; read in task 60, 2026-12-03)
Read against dcr_b3_plan.md (pre-registered before the data). Finite evidence only. Self-reviewed only.

## Receipt (verbatim key lines)
- `B3 enumeration K_done=60 stop=KMAX values=1141708 t=4.1s`
- `B3 residual pairs res=7020 (expect 7020 = exp 19 HRGD) distinctZ=7020`
- `B3 processed 7020/7020 complete capped_values=5175 CLV2=0 [] F4split=0`
- `(Y,wZ): res G1ANY SLFAIL SLCAP`: (14,7): 3898/0/2411/1487; (14,8): 2926/0/1169/1757; (42,8): 154/0/40/114; (98,8): 42/0/10/32.
- `B3 totals(processed) {'res': 7020, 'G1ANY': 0, 'SLFAIL': 3630, 'SLCAP': 3390}`
- `B3 GUARDS PASS K_done=60 res=7020 processed=7020 COMPLETE`, t = 18.3 s.
- SLFAIL examples (Z, Y, wZ, wt v, #factorizations, first 3, ε = frac log2 v):
  - (37828, 14, 7, 7, 2, [(98,386), (37828,)], 0.0145)
  - (76920, 14, 8, 8, 5, [(6,10,1282), (6,12820), (10,7692)], 0.0384)
  - (85800, 98, 8, 7, 5, [(10,66,130), (10,8580), (66,1300)], 0.0034)
  - (153840, 14, 8, 8, 15, …), (154000, 14, 7, 9, 15, …)
  - The ε values among the 25 listed examples lie between 0.0034 and 0.151.

## Reading under the pre-registered rule
1. **Guards PASS.** This covers DPpin, Ylevel, C1, PIN, PF, FAC2, F4, CLV2 = 0, F4split = 0 and STOREDIN. So the data are read.
2. **res = 7020**, so the filter order agrees with exp 19.
3. **COMPLETE:** 7020/7020 pairs were processed.
4. **SLFAIL = 3630 > 0, so rule 5 applies. FA-SL2 is recorded** (failed_approaches_c26.md).
   - For 3630 crossing pairs, *no* minimal factorization of Z, together with Y, has a level-preserving bipartition, and the factorization lists were not truncated.
   - The all-minimal-factorization structural lemma is therefore **false in range**. Its witnesses are explicit and checkable, e.g. Z = 37828 = 98·386 with Y = 14.
5. **G1ANY = 0.** No pair is closed by any refactorization. On the 3390 SLCAP pairs, which hit the 400-list cap, the result is inconclusive. Rule 6 would suggest a rerun with a larger CAP, but this is **not worth queuing**:
   - With G1ANY = 0 on all 7020 pairs, a rerun can at best close some SLCAP pairs, and FA-SL2 stands regardless.
   - The prior (≈60 % SLFAIL > 0) was confirmed. G1ANY = 0 is stronger than predicted: refactoring helped on no pair at all, including product-type Z.
6. **Consequence:** in range, DCR is still closed only **modulo HRGD**, the conditional least-counterexample reduction. The multiplicative-regroup route to unconditional DCR closure is dead in range.

## Sanity of "G1ANY = 0" (is g1_split dead code?)
- No. The same g1_split call removed 24485 − 7020 = 17465 = 16577 (G1C) + 888 (TBv) pairs in the residual filter, so it does return True.
- Refinement can only add bipartitions, since a coarser list's splits survive in a finer list. A failure on every list is therefore mainly a failure on the finest lists.

## Structural reading (hypothesis, unproved)
- The residual DCR pairs behave like the **no-γ1 core of the Γ family**: F = {f_i} ∪ {Y} carries at every bipartition. That matches FA-G4 for DC4.
- So DCR's residual needs the same kind of tool as the Γ-bound: a singleton or subset removal whose weight loss is controlled (HR/HRG type). Regrouping cannot be enough.
- This argues for unifying the two problems. The H-AF line (gamma_af.md, hf_af_j6.md) is the template.
- Witness features to test next, in any later run: Y ∈ {14, 42, 98} only (no 74, 82, 134, 146, 194); 2 to 15 factorizations in the examples; ε small (≤ 0.151 in the examples).

## Status
- **DCR (level ≥ 4 input of AX-IC-0008): unproved.** In range (K ≤ 60) it is closed modulo HRGD only.
- The FA-SL1 and FA-SL2 refutations are finite and exact, conditional on the guarded enumeration (self-reviewed code).
