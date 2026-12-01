#!/usr/bin/env bash
# Full validation of the computational baseline.  Usage: scripts/run_validation.sh [N]
# Default N = 10^8 (needs ~600 MB RAM peak, ~20 s on Apple M1).
set -euo pipefail
cd "$(dirname "$0")/.."
N="${1:-100000000}"
PY=".venv/bin/python"

echo "== integrity of external data"
(cd data/external && shasum -a 256 -c sha256sums.txt)
echo "== build"
mkdir -p build
c++ -O2 -std=c++17 -Wall -Wextra -o build/complexity experiments/cpp/complexity.cpp
c++ -O2 -std=c++17 -Wall -Wextra -o build/lcomplexity experiments/cpp/lcomplexity.cpp
echo "== unit tests (Python reference implementations, OEIS n<=10^4)"
"$PY" -m pytest -q tests
echo "== C++ vs Python cross-check (n <= 3e6)"
"$PY" scripts/crosscheck_cpp.py build/complexity 3000000
echo "== C++ table vs OEIS A005245/A005520/A000792 (n <= $N)"
"$PY" verification/verify_cpp_against_oeis.py build/complexity "$N"
echo "== C++ table vs Altman-Zelinsky Thm 1.6 (n <= $N)"
"$PY" verification/verify_defect_below_one.py build/complexity "$N"
echo "== AX-IC-0004 proof case-check"
"$PY" verification/check_ax_ic_0004.py
echo "== extension case-check (AX-IC-0006 partial; assumes Zhang Cor 2, Cor 4)"
"$PY" verification/check_ax_ic_0006_ext.py
echo "== generated Lean sum cases are up to date with their generator"
"$PY" scripts/gen_lean_sumcases.py | diff -q - proofs/lean/AxiomIC/Two/SumCases.lean
echo "== AX-IC-0005 counterexample certificates (self-contained evaluator)"
"$PY" -I verification/verify_certificates.py
if [ "${SKIP_LEAN:-0}" != "1" ] && command -v lake >/dev/null; then
  echo "== Lean build (proofs/lean)"
  (cd proofs/lean && lake build 2>&1 | tail -1)
fi
echo "== ALL VALIDATION PASSED"
