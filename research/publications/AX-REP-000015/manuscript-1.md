> Exploratory research draft. The arguments below have not been independently verified.

# Level-4 feasibility of the Lemma G grouping approach (task 42, 2026-12-03)
Hand analysis, unreviewed. Finite evidence ≠ theorem. The level-3 claim (proof_level3.md) is under review, and everything below uses it as an inductive hypothesis.

## 1. The value-level principle: good split ⇔ γ = 1
- For a minimal product split v = x·y: level(v) = ℓx + ℓy − 1 + γ, where γ = clog x + clog y − clog(xy) ∈ {0,1}.
- The product bound gives wt(v) ≤ 2^(ℓx+ℓy) = 2^(level(v)+1−γ).
- So a split is product-bounded at the target 2^level **iff γ = 1**, given AX-IC-0008 at lower levels. This holds at any level L.
- Level 4, all patterns (ℓx, ℓy, γ):
  - **good (γ = 1):**
    - (1,3,1): wt ≤ 2·8. Needs the level-3 theorem, which is under review.
    - (2,2,1): wt ≤ 4·4. Uses Cor 4 (Lean).
  - **residual (γ = 0):**
    - (1,4,0);
    - (2,3,0). Its product bound is 4·8 = 32 > 16.
    - Note that (2,2,0) cannot occur at level 4, since it would give level 3.
- Compared with level 3: there, (2,2,0) was handled by a separate FT+Shift theorem (proof_220) that used Form2 parametrizations of *both* sides. At level 4, the analogue (2,3,0) has a level-3 side, and no parametric classification of level-3 values exists. **This is the main obstruction.**

## 2. Exact split criterion via μ (new; generalizes G1)
- For each non-power flattened factor f_i (odd part u_i > 1), put μ_i = 1 − frac(log₂ u_i) ∈ (0,1), and let M_S = Σ_S μ_i.
- Then Γ_S = ⌈M_S⌉ − 1.
  - Proof: Γ_S = |S| − 1 − ⌊Σλ⌋ from G1, with λ = 1 − μ. M_S is never an integer, since a product of odd numbers > 1 is never a power of 2.
- Hence level(P_S) = E_S + ⌈M_S⌉ with E_S = Σ_S(e_i − 1), and **level(v) = E + ⌈M⌉**.
- γ(S, S^c) = ⌈M_S⌉ + ⌈M_{S^c}⌉ − ⌈M⌉ + 1... more precisely, γ = 1 ⇔ ⌈M_S⌉ + ⌈M_{S^c}⌉ = ⌈M⌉ ⇔ **frac(M_S) > frac(M)**. Ties are impossible.
  - Proof: write M_S = a + x. If x < f := frac M, the complement has ceiling ⌊M⌋ − a + 1. If x > f, it has ceiling ⌊M⌋ − a.
- **Fully bad** (no γ = 1 bipartition) ⇔ every proper nonempty sub-multiset S has frac(M_S) < frac(M).
  - Level-1 factors 2^s + 1 have μ_s = 1 − log₂(1 + 2^−s) ∈ {0.415, 0.678, 0.830, 0.912, …} → 1.
  - Higher-level factors may have any μ ∈ (0,1).
- Cross-check at level 3: (1,3,0) is M < 1 (always fully bad); G2(e) had 0 residual. Both are consistent.
- **Sufficient condition for a good split:**
  - If M > 1 and f = frac(M) ≤ 1/2, a good split exists. Order the factors; the first prefix sum exceeding f lies in (f, 2f) ⊂ (f, 1), and that prefix is proper.
  - If M > 1 and f > 1/2, fully bad multisets DO exist. Abstract example: μ = {0.85, 0.85, 0.2}, M = 1.9.

## 3. Level-4 signatures (E + ⌈M⌉ = 4, e_i ≤ 4)
Write c = ⌈M⌉ and E = Σ(e_i − 1). Factor levels ≥ 2 are listed; j is the number of level-1 non-power factors.

| c | E | signatures | status |
|---|---|---|---|
| 1 | 3 | {4}+1^j, {3,2}+1^j, {2,2,2}+1^j; j ≤ 2 (3·0.415 > 1) | **always fully bad** (M < 1). {4}, j = 0, is sum-topped level 4 and needs a Lemma S analogue. The rest is (1,4,0)/(2,3,0). |
| 2 | 2 | {3}+1^j, {2,2}+1^j | fully bad iff all proper subset fracs < M − 1. Possible only if f > 1/2, which forces n ≥ 3 non-power factors. **Concrete candidate:** 9·9·u₃ with μ(u₃) ∈ (0.17, 0.34). Every split is (3,2,0) or (4,1,0). |
| 3 | 1 | {2}+1^j | same criterion, f > 1/2 |
| 4 | 0 | 1^j, 4 ≤ j ≤ 9 | j = 4: wt ≤ 2⁴ directly. j ≥ 5: subset-sum condition on the discrete μ_s; finite in s up to an asymptotic tail. |

- **n = 2 is never fully bad when c ≥ 2:** it would need μ₁, μ₂ < μ₁ + μ₂ − 1.
- **Failed scratch claim (kept on record):** "n = 3 is never fully bad when c = 2."
  - It is WRONG. Counterexample: {0.85, 0.85, 0.2}.
  - The error: I imposed μ_i + 1 < μ_j + μ_k. The real pair condition is only frac(μ_j + μ_k) < f, which is automatic once μ_j + μ_k > 1.
  - **Corrected statement:** for n = 3 and c = 2, fully bad ⇔ max μ_i < M − 1 ⇔ every pair sum > 1.

## 4. Residual classes the approach must handle at level 4
- **R1 — sum-topped level-4 values.** Needs a Lemma S/S3 analogue: x + 2^k with x of level ≤ 4 and the summand small.
- **R2 — (1,4,0):** X·u with X = 2^s + 1. This is the level-4 analogue of G3. Needs P2′/T1-type bounds plus FT+Shift on a parametric family for u. That family is unavailable unless u is sum-topped with known shapes.
- **R3 — (2,3,0)** with the level-3 side being:
  - (a) sum-topped. Lemma S gives wt ≤ 5, and S3 gives explicit families when wt = 5. Then Form2 × S3-families is a parametric FT+Shift problem. **Feasible**: about 2 + 2 + 1 free parameters, so the box grows, but the method is the same as proof_220.
  - (b) itself a (2,2,0)/(1,2,1)… product. This gives a 3-factor FT+Shift over Form2³, with ≤ 6 free parameters. Probably feasible, but the box is large.
  - (c) a (1,3,0) product with γ = 0 → recursion into R2.
- **R4 — c ≥ 2 fully bad multisets**, e.g. 9·9·u₃. These are covered by R3/R2 at the value level once the split is chosen, so no new pattern type arises. However, the level-3 side then carries level-1 factors, i.e. case R3(b/c).

### 4a. Task-43 update: receipt status and verdict (supersedes the provisional verdict below)
- **Receipt (exp 9) is uninformative.** It ended `resource_exhausted` after the k=36 progress line.
  - Guards C1, C2, C3 and K_done were **never printed**, and there are no class, HARD or topology data. See level4_receipt_v1.md.
  - Since no guarded data exist, **no empirical verdict** on R_sum, R_14, R_23 or HARD is possible from it.
  - Rerun queued: level4_probe_v2.py, which streams, prints guarded summaries every 4 stages, and adds the C4 and C5 checks.
- **Hand reframing (new, unreviewed). It changes what the right catalogue is.**
  1. *Powers of 2 are harmless.* If x = 2^m, then γ = 0 but level(y) = level(v) and wt(v) = wt(y). The inductive hypothesis at level 4 for y < v closes this immediately.
     - So R2 = (1,4,0) only matters for x = 2^a(2^s+1).
     - There the needed fact is wt(y) ≤ 8, i.e. information about level-4 values of weight ≥ 9. That is a **level-4** shape question, not a Form3 one.
  2. *Residual ⇒ fully bad flattening.*
     - Every bipartition of a Lemma F flattening is itself a minimal product split. This is because ‖P_S‖ ≤ Σ_S k_i, and the total equals ‖v‖.
     - So a value with no γ = 1 minimal split (probe class R_*) has a **fully bad** flattened multiset (§2 criterion).
     - Its atoms are leaves or sum-topped subtrees of level ≤ 4.
  3. *Consequence.* A (2,3,0) split whose level-3 side is a *product* never needs a Form3 shape for that product.
     - Regrouping reduces it to the fully-bad atom multiset, i.e. the §3 signatures with c ≥ 1.
     - What remains needs only shapes of **sum-topped atoms**:
       - level 2: Form2, done (Lean);
       - level 3: S/S3, under review;
       - level 4: an "S4" lemma, which does not exist yet.
     - It also needs the R2 weight-≥9 fact in (1).
- **Verdict (task 43):**
  - A Form3 catalogue of *all* weight-≥5 level-3 values is the **wrong unit** and is not needed. The flattening already removes product-shaped level-3 factors.
  - Level 4 via Lemma G is **plausibly feasible but not established**. It requires three things:
    - (i) an S4 sum-topped shape lemma;
    - (ii) a finite/parametric treatment of the fully-bad atom multisets in §3 (c = 1 always fully bad; c ≥ 2 only when f > 1/2);
    - (iii) R2 with x = 2^a(2^s+1), against y of weight ≥ 9.
  - How large (i)–(iii) are is exactly what the v2 receipt measures: the signature table, HARD (1,4)-only counts, and the f3 sum-only vs product split.
  - **Decision rule for the v2 receipt:**
    - If HARD is supported only on signatures whose atoms are sum-topped with explicit shapes, and (1,4)-only HARD = 0 in range, proceed with S4 + FT+Shift.
    - If (1,4)-only HARD is large, or the atoms of residual signatures are unstructured, park level 4 and record it in failed approaches.
- **Failed/aborted run (recorded):** the level4_probe.py v1 design was "keep all splits, analyze at end". It produced no data under the executor's resource cap. Do not reuse it.

**Earlier verdict (task 42, provisional; kept for the record):**
- The Lemma G grouping reduces level 4 to the finitely many pattern types R1–R3.
- Unlike level 3, R3 has no single parametric family. The approach is feasible only if a level-3 *shape* classification (the analogue of Form2) is extracted from proof_level3.md.
- **Next lever:** a "Form3" catalogue of level-3 values of weight ≥ 5. The γ = 1 splits only need wt ≤ 8. In (2,3,0), the bound fails only if wt(x)·wt(y) > 16, i.e. wt(level-3 side) ≥ 5, given wt(level-2 side) = 4 (or wt₃ ≥ 6 with wt₂ = 3).
  - So only level-3 values of weight ≥ 5 (≥ 6 when wt₂ = 3) need shapes.
  - level4_probe.py reports exactly this **HARD** set.

## 5. Enumerator (queued): level4_probe.py
- Level-limited exact enumeration (L = 4), with **all** minimal product splits recorded per value.
- It classifies every level-4 value: P_good (γ = 1 split), R_sum, R_14/R_23 (+sum), plus HARD (every split has wt(x)wt(y) > 16).
- It reports residual flattened signatures and the topology of the (2,3,0) splits.
- **Guards:** C1 DP cross-check (n ≤ 3000); C2 level identity for every split; C3 level ≤ 2 bounds; stage-discard guard.
- **PASS** iff C1 PASS, C2 = 0 and C3 = 0.
- **Interpretation plan:**
  - If HARD is empty or small, with explicit shapes, then a Form3 catalogue restricted to wt ≥ 5 level-3 values is the next step.
  - If HARD is large, level 4 via grouping is impractical; park it and record this in failed_approaches.
