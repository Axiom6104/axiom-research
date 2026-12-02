# Plan: proving the level-3 classification (AX-IC-0010), and with it T3 and AX-IC-0011 for L = 3

## Target invariant
This mirrors `band_invariant` in Level2Class.lean. For every expression e with k = e.ones and value v:

  2^k < 8v  ⇒  Band3 k v,

where Band3 k v means that v is TopForm or Form2 (the level ≤ 2 cases already formalized), or v is a valid instance of one of the 15 shapes, with the k − M(v) ≤ 3 condition built in.

## Induction cases (structural induction on e)
1. **Sum e = a + b, with val b ≤ val a.**
   - `sum_yN` gives val b < 2^(level+1) ≤ 16. So b ∈ {2, 4, …, 14}, and a has level ≤ 3 − ‖b‖ + (carry).
   - Each b gives a finite case analysis over the shapes of a, like `sum_small`.
2. **Product without a carry.** level(ab) = la + lb ≤ 3, so (la, lb) ∈ {(1,1), (1,2), (2,1)}.
   - The product of the forms is again a shape. This needs a "shape algebra" lemma per pair, like `form2_shift` and `hard_product`.
3. **Product with a carry.** Here la + lb = 4.
   - **(2,2):** Form2 × Form2 with m(a)·m(b) > 2. This is a finite list of small-exponent patterns (data: weight ≤ 8 always).
   - **(1,3):** 2^x(2^y+1) times a level-3 b, with m(b) > 2/(1+2^(−y)).
     - Data: this happens only for y ≤ 7.
     - Using AX-IC-0011 at level 3 inductively (the mantissa bound is part of the invariant), y ≥ 8 is impossible.
     - For y ≤ 7, b must lie in the top part of its shape family, which is a finite pattern list per shape.

## Engineering
- The number of cases is large: 15 shapes and up to about 3,000 truncated patterns per carry family.
- Hand-writing them is impractical. The plan is a **generator** (untrusted, with Lean checking every case), like `gen_lean_specific_bounds.py`.
  1. Represent shapes and patterns symbolically, with exponents either fixed small values or "≥ T" variables.
  2. For each induction case, emit a lemma that closes the case by `omega`/`nlinarith` on the exponent variables.
- **Risks:**
  - Elaboration time and memory: split the work into many files, keeping each under the 2 GB budget.
  - Making the truncation thresholds rigorous: the "≥ T" patterns need inequality reasoning, not enumeration.

## Status
Not started in Lean. The data and the case structure are established (see `results/2026-12-01-level3-data.md` and `results/2026-12-01-max-mantissa.md`).

## Worked sub-case: (2,2) carry for B × B (2026-12-01)
- **Setup.** Take a = 2^d(2^α+1)(2^β+1) and b = 2^e(2^γ+1)(2^δ+1), with α < β and γ < δ. A carry means (1+2^(−α))(1+2^(−β))(1+2^(−γ))(1+2^(−δ)) > 2.
- **α = 1 or γ = 1.** If α, γ ≥ 2, the product is at most (5/4)(9/8)(5/4)(9/8) ≈ 1.977 < 2.
- **Case α = γ = 1.** The value is 9·(2^β+1)(2^δ+1)·2^j, so wt ≤ wt(9)·2·2 = 8.
- **Case α = 1, γ ≥ 2.** Then (1+2^(−β))(1+2^(−γ))(1+2^(−δ)) > 4/3, which forces small exponents. For example, γ = 2 needs min(β, δ) small. The value becomes C·(2^x+1) with C from a finite list (45, 75, 135, …, each of weight ≤ 4), so wt ≤ 8.
- **General method.** Fix the forced-small exponents, write the value as C·∏(2^(x_i)+1) over the free exponents, and use submultiplicativity: wt ≤ wt(C)·2^(#free). Check wt(C)·2^(#free) ≤ 8 over the finite list of C. Where this crude bound fails, refine with exact weights for small free exponents.
- **Limitation.** This handles the weight bound. The full invariant (Band3) also needs the product to be identified as one of the 15 shapes, which works the same way.
- **Note on (1,3).** Weight plus the mantissa bound alone cannot close the (1,3) carry case. They give y ≤ 7 but only wt ≤ 16. The shape structure of b is needed.
