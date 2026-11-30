"""Test Zhang (arXiv:2411.19364) Conjecture 2 and Question 4 on the exact table.

Conjecture 2: for m >= 0, r >= 1:  ||2^m 6^r||_2 = m + 3r  and
                                   ||2^m 10^r||_2 = m + 4r.
Theorem 2 (Zhang) proves the 6^r case for r <= 7 and the 10^r case for r <= 4,
and leaves  m+3r-1 <= ||2^m 6^r||_2 <= m+3r  (r = 8, 9)  and
            m+19   <= ||2^m 10^5||_2 <= m+20  open.
Question 4: ||2^m (2^u + 2)^r||_2 = m + (u+1) r  for m >= 0, u >= 2, r >= 1?

Usage: python experiments/python/zhang_conj2.py build/lcomplexity T
"""

import subprocess
import sys
import tempfile
from pathlib import Path


def main():
    binary, T = sys.argv[1], int(sys.argv[2])
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "f.bin"
        subprocess.run([binary, "2", str(T), str(out)], check=True)
        f = out.read_bytes()

    def c2(n):  # ||n||_2 for even n with n/2 <= T
        assert n % 2 == 0 and 1 <= n // 2 <= T
        return f[n // 2 - 1]

    N = 2 * T
    fails = []
    for base, per in ((6, 3), (10, 4)):
        r = 1
        while base ** r <= N:
            row = []
            m = 0
            while 2 ** m * base ** r <= N:
                v = c2(2 ** m * base ** r)
                pred = m + per * r
                row.append(f"m={m}:{v}{'' if v == pred else '(pred ' + str(pred) + ')'}")
                if v != pred:
                    fails.append((base, r, m, v, pred))
                m += 1
            print(f"||2^m {base}^{r}||_2: " + " ".join(row))
            r += 1
    print("Conjecture 2 deviations (base, r, m, value, predicted):", fails)

    q4 = []
    checked = 0
    for u in range(2, 40):
        b = 2 ** u + 2
        r = 1
        while b ** r <= N:
            m = 0
            while 2 ** m * b ** r <= N:
                checked += 1
                v, pred = c2(2 ** m * b ** r), m + (u + 1) * r
                if v != pred:
                    q4.append((u, r, m, v, pred))
                m += 1
            r += 1
    print(f"Question 4: checked {checked} cases; deviations (u, r, m, value, predicted): {q4[:30]}")


if __name__ == "__main__":
    main()
