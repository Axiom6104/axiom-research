# Checked Lean statement

```lean
MK.uniform_density47 : ∀ (N : ℕ),
  {n ∈ Finset.Ioc 0 (2 ^ N) | ∃ e, MC.val e = n ∧ 2 ^ (1000 * e.leaves) ≤ n ^ 1047}.card ≤ (N + 1) * MK.F47 N
```

Source SHA-256: `111dd97272c4190bcec8b21455f2cb2c063a58c521a06c44730ca18d9719f069`

Independent replay: `81b393f9e6214fdfb516793c8179bf58`.

'MK.uniform_density47' depends on axioms: [propext, Classical.choice, Quot.sound]

The finite inequality is receipt-backed. The natural-density consequence follows analytically. Priority and optimality of the coefficient remain unresolved.
