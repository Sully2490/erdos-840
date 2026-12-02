#!/usr/bin/env bash
# Reproduce the checks in this repository.
# Usage:
#   ./scripts/run_all.sh              # computations (fast set) and, if available, the Lean checks
#   ./scripts/run_all.sh --full       # additionally: regenerate the branch-and-bound certificate, the tree-size runs,
#                                     # and the long CP-SAT runs (about 1 h)
#   ./scripts/run_all.sh --lean-only  # Lean checks only
#
# Lean checks need
#   LEAN_CHECK_CIO  path to a checker for the formal-conjectures pin (Lean v4.35.0-rc2, Mathlib 0653561, formal-conjectures 6adcbe1)
#   LEAN_CHECK      path to a checker for Lean v4.33.1 with a Mathlib/formal-conjectures checkout
# (each is a script that elaborates one file, rejects errors/sorry/non-standard axioms, and prints `#print axioms` output).
# Each AutoconvolutionUpper check takes about 7 minutes and about 8 GB of RAM (6.3 GB of that is Mathlib itself).
# The upstream bridges (Bridge840*.lean) additionally need VALIDATOR_DIR and FC_840, see scripts/autoconv/bridge.sh.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"; mkdir -p logs data
MODE="${1:-}"; mkdir -p build
lean_checks() {
  if [ -n "${LEAN_CHECK_CIO:-}" ]; then
    for f in Erdos840 AutoconvolutionUpper; do
      echo "== $f.lean on Lean v4.35.0-rc2"; "$LEAN_CHECK_CIO" lean/$f.lean 2>&1 | tee logs/$f.cio.log | grep -E "axioms|elapsed|LEAN_CHECK"
    done
  else echo "LEAN_CHECK_CIO not set: skipping Lean v4.35.0-rc2 checks"; fi
  if [ -n "${LEAN_CHECK:-}" ]; then
    for f in Erdos840 AutoconvolutionUpper; do
      echo "== $f.lean on Lean v4.33.1"; "$LEAN_CHECK" lean/$f.lean 2>&1 | tee logs/$f.v4331.log | grep -E "axioms|LEAN_CHECK"
    done
  else echo "LEAN_CHECK not set: skipping Lean v4.33.1 checks"; fi
  if [ -n "${VALIDATOR_DIR:-}" ] && [ -n "${FC_840:-}" ]; then bash scripts/autoconv/bridge.sh 2>&1 | tee logs/Bridge840AC.log | tail -12
  else echo "VALIDATOR_DIR / FC_840 not set: skipping the upstream bridges"; fi
}
[ "$MODE" = "--lean-only" ] && { lean_checks; exit 0; }
echo "== large-scale constructions"; for q in 101 401 1009; do python3 scripts/constructions.py $q; done | tee data/constructions.log | head -3
echo "== single-element saturation"; (python3 scripts/saturation.py 101; python3 scripts/saturation.py 401) | tee data/saturation.log
if [ "$MODE" = "--full" ]; then
  python3 scripts/exact_s.py 36 45 data/exact_s.json 5        # exact s(k,n) with CP-SAT, about 1 h
  python3 scripts/exact_sym.py 36 30 data/exact_sym.json 3
fi
python3 scripts/analyze.py | tee data/analysis.txt
if [ "$MODE" = "--full" ]; then
  echo "== finite-binning numerics"; python3 scripts/autoconv/minmax.py 5 6 7 8 9 10 12 16
  python3 scripts/autoconv/gen_cert.py 6 29 50 0.5805 build/M6_29_50.json     # exact certificate, ~30 s (needs scipy)
  python3 scripts/autoconv/mkforest.py build/M6_29_50.json cert6 build/cert6.frag 700 60
  python3 scripts/autoconv/assemble.py build/cert6.frag build/AutoconvolutionUpper.lean && cmp build/AutoconvolutionUpper.lean lean/AutoconvolutionUpper.lean && echo "certificate reproduces lean/AutoconvolutionUpper.lean byte-for-byte"
  g++ -O2 -o build/bb scripts/autoconv/bb.cpp && ./build/bb 6 0.5757 300000000          # naive box bound, ~1.5e7 leaves
  for cfg in "6 0.578" "7 0.59" "8 0.60"; do set -- $cfg; python3 scripts/autoconv/bb_lp.py $1 $2 400000; done
fi
lean_checks
