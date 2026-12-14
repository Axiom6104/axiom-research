# Checked Lean statement

```lean
MK.campbell_conj1_fails_r22_all : ∀ (s : ℕ),
  123361824 ≤ s →
    ¬∀ (n : ℕ), 2 ^ (22 * s) ≤ n → n < 2 ^ (22 * (s + 1)) → ∃ e, MC.val e = n ∧ e.leaves ≤ (22 + 1) * s + 2 ^ 22 - 2
```

Source SHA-256: `c1365b6817f09977db0bb01a937dade7b5c5ac9cda7789b8f22371ac2589620f`

Independent replay: `a9e2706505f341b4bfc831a1ab9ba0cf`.

'MK.campbell_conj1_fails_r22_all' depends on axioms: [propext, Classical.choice, Quot.sound]

The theorem gives an existential counterexample in each block above the stated threshold. The comparison with Conjecture 1 uses the supplied transcription pending direct inspection of §3.1. Public priority remains unresolved.
