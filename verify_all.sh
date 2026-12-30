#!/usr/bin/env bash
# verify_all.sh: one-command verification of Python/C++ suites, YAML metadata, LaTeX, and Lean 4.37.0 core.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [--quick] [Lean options]

Part 1  Deterministic Python verification suites (verify/*.py, scripts/verify_w5_sts1.py),
        exact rational and 3-prime CRT verifier (scripts/verify_w4_sts2.py),
        YAML validation of lean/formalization.yaml, and a temp-directory LaTeX
        compilation check (if pdflatex or tectonic is installed).
Part 2  4-gate Lean 4.37.0 audit (lean/verify_all.sh):
        source hygiene, lake build --wfail, leanchecker -v kernel replay,
        and 23-theorem axiom audit in Audit.lean.

  --python-only   Run Part 1 only (Python/C++ suites, YAML check, temp LaTeX check).
  --lean-only     Run Part 2 only (4-gate Lean 4.37.0 verification).
  --quick         Pass --quick to scripts/verify_w4_sts2.py (skips the ~4 min full
                  pure-Fraction g_3 and C++ 3-prime CRT f_4 loops; keeps all linear
                  solves, 3-uniform Sinkhorn constancy, Tr(A^4), and Laurent checks).
  --help          Show this text.

Options for Part 2 (--lean-only or default):
  --skip-build    Repeat the audit on an existing build, compiling nothing.
  --build-only    Stop after Gate 2 (hygiene and lake build --wfail).
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
BUILD_ONLY=0
QUICK=0
PART1_SKIPPED=0
LEAN_ARGS=()
MODE=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only|--lean-only)
      [[ -z "$MODE" || "$MODE" == "$1" ]] || { echo "Choose one verification mode" >&2; exit 2; }
      MODE="$1" ;;
  esac
  case "$1" in
    --python-only) RUN_LEAN=0 ;;
    --lean-only) RUN_PYTHON=0 ;;
    --quick) QUICK=1 ;;
    --build-only) BUILD_ONLY=1; LEAN_ARGS+=("$1") ;;
    --skip-build|--keep-build) LEAN_ARGS+=("$1") ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [[ "${#LEAN_ARGS[@]}" -gt 0 && "$RUN_LEAN" -eq 0 ]]; then
  echo "Lean build options cannot be combined with --python-only" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }
if [[ "$RUN_LEAN" -eq 1 ]]; then
  if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Deterministic Python/C++ suites, YAML check, and temp-dir LaTeX build"
  unset PYTHONOPTIMIZE
  export PYTHONDONTWRITEBYTECODE=1
  export PYTHONINTMAXSTRDIGITS=0
  export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
  export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}"
  export MKL_NUM_THREADS="${MKL_NUM_THREADS:-1}"
  PY_START=$SECONDS
  OUT="$(mktemp -d)"
  trap 'rm -rf "$OUT"' EXIT

  SCRIPTS=(
    "verify/parallel.py"
    "verify/verify_growing_k_parallel_classes.py"
    "verify/configs.py"
    "verify/variance.py"
    "verify/census_and_mcmc_check.py"
    "scripts/verify_w5_sts1.py"
  )
  FAILED=0
  for s in "${SCRIPTS[@]}"; do
    bname="$(basename "$s" .py)"
    if "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err"; then
      echo "  PASS: $s"
    else
      echo "  FAIL: $s" >&2
      cat "$OUT/$bname.out" "$OUT/$bname.err" >&2
      FAILED=1
    fi
  done

  W4_ARGS=()
  if [[ "$QUICK" -eq 1 ]]; then
    W4_ARGS+=("--quick")
  fi
  if "$PYTHON" -B "$DIR/scripts/verify_w4_sts2.py" ${W4_ARGS[@]+"${W4_ARGS[@]}"} >"$OUT/verify_w4_sts2.out" 2>"$OUT/verify_w4_sts2.err"; then
    if [[ "$QUICK" -eq 1 ]]; then
      echo "  PASS: scripts/verify_w4_sts2.py --quick"
    else
      echo "  PASS: scripts/verify_w4_sts2.py (full pure-Fraction g_3 + 3-prime CRT f_4 + 3-uniform Sinkhorn)"
    fi
  else
    echo "  FAIL: scripts/verify_w4_sts2.py" >&2
    cat "$OUT/verify_w4_sts2.out" "$OUT/verify_w4_sts2.err" >&2
    FAILED=1
  fi

  if [[ "$FAILED" -ne 0 ]]; then
    echo "PYTHON/C++ CHECKS FAILED" >&2
    exit 1
  fi

  if command -v ruby >/dev/null 2>&1; then
    ruby -ryaml -e 'YAML.safe_load(File.read(ARGV[0]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed cleanly (ruby YAML)"
  elif "$PYTHON" -B -c 'import yaml' 2>/dev/null; then
    "$PYTHON" -B -c 'import sys, yaml; yaml.safe_load(open(sys.argv[1]))' "$DIR/lean/formalization.yaml"
    echo "  PASS: lean/formalization.yaml parsed cleanly (PyYAML)"
  else
    echo "  SKIP: neither ruby nor PyYAML found for formalization.yaml validation"
    PART1_SKIPPED=1
  fi

  mkdir -p "$OUT/tex"
  cp "$DIR/paper/paper.tex" "$OUT/tex/paper.tex"
  if command -v pdflatex >/dev/null 2>&1; then
    (cd "$OUT/tex" && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null && pdflatex -interaction=nonstopmode -halt-on-error paper.tex >/dev/null && test -s paper.pdf)
    echo "  PASS: paper/paper.tex temp-dir build (pdflatex)"
  elif command -v tectonic >/dev/null 2>&1; then
    (cd "$OUT/tex" && tectonic -X compile paper.tex --keep-logs >/dev/null && test -s paper.pdf)
    echo "  PASS: paper/paper.tex temp-dir build (tectonic)"
  else
    echo "  SKIP: neither pdflatex nor tectonic found; skipped temp-dir LaTeX build"
    PART1_SKIPPED=1
  fi

  PY_ELAPSED=$((SECONDS - PY_START))
  TOTAL_SCRIPTS=$(( ${#SCRIPTS[@]} + 1 ))
  if [[ "$PART1_SKIPPED" -eq 1 ]]; then
    PYTHON_RESULT="PARTIAL (${TOTAL_SCRIPTS} of ${TOTAL_SCRIPTS} suites passed; YAML or LaTeX check skipped, ${PY_ELAPSED}s)"
  else
    PYTHON_RESULT="PASS (${TOTAL_SCRIPTS} of ${TOTAL_SCRIPTS} suites + YAML + LaTeX, ${PY_ELAPSED}s)"
  fi
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: 4-gate Lean 4.37.0 companion audit"
  [[ -x "$LEAN_VERIFY" ]] || { echo "Not found or not executable: $LEAN_VERIFY" >&2; exit 1; }
  LEAN_START=$SECONDS
  "$LEAN_VERIFY" ${LEAN_ARGS[@]+"${LEAN_ARGS[@]}"} || {
    echo "LEAN VERIFICATION FAILED" >&2
    exit 1
  }
  LEAN_ELAPSED=$((SECONDS - LEAN_START))
  if [[ "$BUILD_ONLY" -eq 1 ]]; then
    LEAN_RESULT="PASS (2 of 4 gates, ${LEAN_ELAPSED}s)"
  else
    LEAN_RESULT="PASS (4 of 4 gates, ${LEAN_ELAPSED}s)"
  fi
fi

echo
echo "Result"
echo "  Python/C++ checks: $PYTHON_RESULT"
echo "  Lean core:         $LEAN_RESULT"
if [[ "$RUN_PYTHON" -eq 1 && "$RUN_LEAN" -eq 1 && "$BUILD_ONLY" -eq 0 && "$PART1_SKIPPED" -eq 0 ]]; then
  echo "EVERYTHING PASSED."
elif [[ "$BUILD_ONLY" -eq 1 || "$PART1_SKIPPED" -eq 1 ]]; then
  echo "Partial verification completed."
else
  echo "The requested part passed."
fi
