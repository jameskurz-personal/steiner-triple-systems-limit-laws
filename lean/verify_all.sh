#!/usr/bin/env bash
# lean/verify_all.sh: 4-gate Lean 4.37.0 verification for STSLimitLaws.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"
export PATH="$HOME/.elan/bin:$PATH"

SKIP_BUILD=0
BUILD_ONLY=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    --keep-build) ;;
    --jobs) shift ;;
    --jobs=*) ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
  shift
done

echo "=== Gate 1: Source hygiene ==="
LEAN_FILES=(STSLimitLaws.lean STSLimitLaws/ParallelClassesAndLedger.lean Audit.lean)
for f in "${LEAN_FILES[@]}"; do
  head -n 1 "$f" | grep -qx 'module' || { echo "FAIL: $f missing 'module' header" >&2; exit 1; }
  if grep -En '\b(sorry|admit|native_decide|implemented_by|extern)\b' "$f" >/dev/null; then
    echo "FAIL: forbidden token in $f" >&2
    grep -En '\b(sorry|admit|native_decide|implemented_by|extern)\b' "$f" >&2
    exit 1
  fi
  if grep -En '^\s*axiom\b' "$f" >/dev/null; then
    echo "FAIL: custom axiom declaration in $f" >&2
    exit 1
  fi
done
echo "  PASS: All ${#LEAN_FILES[@]} files have 'module' headers and zero forbidden tokens."

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Gate 2: Strict build (lake build --wfail) ==="
  lake build --wfail
  echo "  PASS: lake build --wfail succeeded with zero warnings."
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
  echo "Build-only mode complete (Gates 1-2 passed)."
  exit 0
fi

echo "=== Gate 3: Independent kernel replay (leanchecker -v) ==="
lake env leanchecker -v STSLimitLaws.ParallelClassesAndLedger STSLimitLaws Audit
echo "  PASS: leanchecker -v replayed all 3 modules cleanly."

echo "=== Gate 4: Axiom audit (Audit.lean) ==="
AUDIT_OUT="$(lake env lean Audit.lean 2>&1)"
AX_COUNT="$(printf '%s\n' "$AUDIT_OUT" | grep -c "depends on axioms:")"
if [[ "$AX_COUNT" -ne 23 ]]; then
  echo "FAIL: expected 23 audited declarations, saw $AX_COUNT" >&2
  exit 1
fi
if printf '%s\n' "$AUDIT_OUT" | grep "depends on axioms:" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' >/dev/null; then
  echo "FAIL: non-standard axiom detected!" >&2
  printf '%s\n' "$AUDIT_OUT" | grep "depends on axioms:" >&2
  exit 1
fi
echo "  PASS: All 23 audited declarations depend strictly on [propext, Classical.choice, Quot.sound]."
echo "ALL 4 LEAN GATES PASSED."
