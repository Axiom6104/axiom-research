"""Cross-check the C++ engine against the Python reference implementations.

Usage: python scripts/crosscheck_cpp.py <path-to-complexity-binary> N
Runs the binary for N, reads its raw output, and compares against
complexity_pruned(N) (which is itself tested against the unpruned reference
and OEIS A005245 in tests/).  Exits non-zero on any mismatch.
"""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments" / "python"))
from complexity import complexity_pruned  # noqa: E402


def main():
    binary, N = sys.argv[1], int(sys.argv[2])
    with tempfile.TemporaryDirectory() as td:
        out = Path(td) / "c.bin"
        subprocess.run([binary, str(N), str(out)], check=True)
        cpp = out.read_bytes()
    py = complexity_pruned(N)
    bad = [n for n in range(1, N + 1) if cpp[n - 1] != py[n]]
    print(f"N={N} mismatches={len(bad)} first={bad[:10]}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
