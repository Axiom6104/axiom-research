# Level-3 structure: carry products and the maximum mantissa per level (2026-12-01)

## 1. Carry products (the crux of a direct proof of T3)
- **(2,2) case.** All 2,557 Form2 values with exponents ≤ 22 give 191,280 carry products a·b (M(ab) = M(a) + M(b) + 1). Their **maximum weight is 8**. Without the carry condition the maximum is 16.
- **(1,3) case.** Take a = 2(2^y+1) and every level-3 b ≤ 2·10⁹ (75,270 numbers).
  - Carry products exist only for y ≤ 7: 15477, 3555, 1204, 336, 65, 20, 20 for y = 1..7. There are none for y = 8..10, 15, 20, 30, 40.
  - All carry products have weight ≤ 8, including products far beyond 2·10⁹. This extends the evidence for AX-IC-0008 beyond the table, restricted to this product structure.

## 2. Maximum mantissa per level (`experiments/python/level_max_mantissa.py`)
- **Exact output.** Among even n ≤ 2·10⁹ that are not powers of 2, the maximum of n / 2^M(n) at each level:
```
level 1: 2 - 1/2        at n = 6        = 2·3
level 2: 2 - 1/8        at n = 60       = 4·15
level 3: 2 - 1/128      at n = 2040     = 8·255
level 4: 2 - 1/32768    at n = 1048560  = 16·65535
level 5: 2 - 1/8388608  at n = 268435440 (range-limited; the conjectured extremal 2^j(2^32-1) exceeds the table)
```
- **Pattern.** For L ≤ 4 the maximum is exactly 2 − 2^(1−2^L), attained by 2^j(2^(2^L) − 1).
- **Explanation of the extremal value.** 2^(2^L) − 1 = ∏_{i<L}(2^(2^i) + 1) is a product of L level-1 factors. Their mantissas multiply telescopically to 2(1 − 2^(−2^L)).
- **Run details:** 11.7 s, 1.64 GB peak RSS (mostly the memory-mapped table), chunks of 10⁷.

## 3. Consistency with the level-3 shapes
Over all valid level ≤ 3 values of the 15 shapes of AX-IC-0010 (exponents ≤ 16, powers of 2 excluded), the maximum mantissa is exactly 255/128 = 2 − 1/128. It is attained by (2+P)(2+P)(2+P) with exponents (2, 3, 5), i.e. 2040. There are 0 violations. So AX-IC-0010 implies AX-IC-0011 at L = 3, as well as T3, up to making the exponent truncation rigorous.
