#!/usr/bin/env bash
# One-command verification of the Lean development (proofs/lean).
#
#   scripts/verify_lean_package.sh            # uses an existing Mathlib cache if present
#
# Requires: elan (https://github.com/leanprover/elan) on PATH and network access for the
# first `lake exe cache get`.  The toolchain and every dependency are pinned in
# proofs/lean/lean-toolchain and proofs/lean/lake-manifest.json.
# Steps:
#   1. check pinned toolchain / Mathlib revision;
#   2. fetch prebuilt Mathlib (no local Mathlib compilation);
#   3. build the AxiomIC library;
#   4. scan sources for sorry/admit/axiom/native_decide/unsafe/implemented_by/extern/opaque;
#   5. check that generated proof files are in sync with their generators (needs python3);
#   6. run Audit.lean and compare its output byte-for-byte with audit.expected.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
# Resolve the Python interpreter BEFORE changing directory (a relative PYTHON path would
# otherwise break and silently skip step 5).  Prefer the repo venv, then python3.
if [ -n "${PYTHON:-}" ]; then
  PY="$(cd "$(dirname "$PYTHON")" && pwd)/$(basename "$PYTHON")"
elif [ -x "$ROOT/.venv/bin/python" ]; then
  PY="$ROOT/.venv/bin/python"
else
  PY="$(command -v python3 || true)"
fi
cd "$ROOT/proofs/lean"

echo "== 1. pinned versions"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
grep -q '"rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"' lake-manifest.json
echo "toolchain $(cat lean-toolchain); mathlib fc4f59e5 (tag v4.36.0)"

echo "== 2. prebuilt Mathlib"
if [ "${SKIP_CACHE_GET:-0}" = "1" ]; then
  echo "skipped (SKIP_CACHE_GET=1; uses the Mathlib build already present in .lake)"
else
  lake exe cache get   # note: re-downloads ~0.5 GB into ~/.cache/mathlib if that cache was deleted
fi

echo "== 3. build"
lake build

echo "== 4. forbidden constructs"
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b' AxiomIC/ AxiomIC.lean Audit.lean; then
  echo "FORBIDDEN CONSTRUCT FOUND"; exit 1
fi
echo "none"

echo "== 5. generated files in sync"
if [ -z "$PY" ] || ! [ -x "$PY" ]; then
  echo "ERROR: no Python interpreter found; cannot check generated files (set PYTHON=...)"; exit 1
fi
for spec in "gen_lean_sumcases.py:SumCases" "gen_lean_sumcases.py --unconditional:SumCasesU" \
            "gen_lean_specific_bounds.py:SpecificBounds" "gen_lean_specific_bounds.py --cor4:SpecificBounds4" \
            "gen_lean_sumcases.py --ext:SumCasesX" "gen_lean_specific_bounds.py --t3:SpecificBoundsT" \
            "gen_lean_sumcases.py --t3:SumCasesT"; do
  gen=${spec%%:*}; file=${spec##*:}
  # shellcheck disable=SC2086
  "$PY" "$ROOT"/scripts/$gen 2>/dev/null | diff -q - "AxiomIC/Two/$file.lean" > /dev/null \
    || { echo "ERROR: AxiomIC/Two/$file.lean is out of sync with scripts/$gen"; exit 1; }
  echo "$file: in sync"
done

echo "== 6. audit"
lake env lean Audit.lean > /tmp/axiomic_audit_$$.txt 2>&1
diff audit.expected /tmp/axiomic_audit_$$.txt
rm -f /tmp/axiomic_audit_$$.txt
grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" audit.expected
echo "== LEAN PACKAGE VERIFIED"
