# Open problems (status as verified 2026-11-30)

"Open" below means that our sources state it is open, and that we found no resolution
in the searches recorded in `literature/README.md`. This is **not** proof that the
problems are open. Re-check before claiming novelty.

| ID | Problem | Evidence it is open | Known partial results |
|---|---|---|---|
| OP-1 | C(2^a 3^k) = 2a + 3k for all a, k with a + k ≥ 1. The case k = 0 is C(2^n) = 2n | Stated as a conjecture by Altman 2018 (abstract), He 2023 (App. A.1) and Zhang 2024 (Conj. 1) | Proved for a ≤ 48 (Altman 2018); no counterexample up to 2^126 (He) |
| OP-2 | C(2^i 3^j 5^k) = 2i + 3j + 5k for k ≤ 5 | Conjectured by Iraids et al. (via He 2023); He found no counterexample ≤ 10^36 | Small cases are covered by the δ < 1 classification (5·2^a 3^k for a ≤ 3) |
| OP-3 | Best constant α with C(n) ≤ α log₃ n for all n > 1 | He 2023 conclusion: "can it be 3 + ε?" | α ≤ 4.125 (Zelinsky 2022) |
| OP-4 | limsup C(n)/log₃ n and the structure of the set of values of C(n)/log₃ n in [3, 4.755] | Čerņenoks et al. 2014 | Conjectured value 3.37 (Iraids et al., per search snippet [SEC]) |
| OP-5 | Can C(n) be computed in time polylogarithmic in n? Are there any hardness results? | He 2023 conclusion | O(n^0.6154) |
| OP-6 | Effective bounds on the stabilization exponent K(n) | Altman 2018 abstract (an algorithm exists) | **Unverified** whether an explicit bound in terms of δ(n) is open |
| OP-7 | Questions on 2-complexity and ℓ-complexity | Zhang 2024 abstract | Paper not yet read |
