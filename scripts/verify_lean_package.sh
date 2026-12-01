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
cd "$(dirname "$0")/../proofs/lean"

echo "== 1. pinned versions"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
grep -q '"rev": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"' lake-manifest.json
echo "toolchain $(cat lean-toolchain); mathlib fc4f59e5 (tag v4.36.0)"

echo "== 2. prebuilt Mathlib"
lake exe cache get

echo "== 3. build"
lake build

echo "== 4. forbidden constructs"
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque)\b' AxiomIC/ AxiomIC.lean Audit.lean; then
  echo "FORBIDDEN CONSTRUCT FOUND"; exit 1
fi
echo "none"

echo "== 5. generated files in sync"
PY="${PYTHON:-python3}"
if command -v "$PY" >/dev/null; then
  "$PY" ../../scripts/gen_lean_sumcases.py | diff -q - AxiomIC/Two/SumCases.lean
  "$PY" ../../scripts/gen_lean_sumcases.py --unconditional | diff -q - AxiomIC/Two/SumCasesU.lean
  "$PY" ../../scripts/gen_lean_specific_bounds.py 2>/dev/null | diff -q - AxiomIC/Two/SpecificBounds.lean
  echo "in sync"
else
  echo "python3 not found; skipped (the generated files are checked by Lean regardless)"
fi

echo "== 6. audit"
lake env lean Audit.lean > /tmp/axiomic_audit_$$.txt 2>&1
diff audit.expected /tmp/axiomic_audit_$$.txt
rm -f /tmp/axiomic_audit_$$.txt
grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" audit.expected
echo "== LEAN PACKAGE VERIFIED"
