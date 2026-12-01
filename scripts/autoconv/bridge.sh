#!/usr/bin/env bash
# Compile lean/AutoconvolutionUpper.lean (and lean/Erdos840.lean) to .oleans and check lean/Bridge840AC.lean and
# lean/Bridge840.lean, which import the upstream
# formal-conjectures file ErdosProblems/840.lean and our compiled module.
# Needs a Conjectures.io-style validator checkout (Lean v4.35.0-rc2, Mathlib 0653561, formal-conjectures 6adcbe1) whose
# `lake env` can see formal-conjectures; set VALIDATOR_DIR to it.  Upstream 840.lean has no prebuilt .olean there, so it is
# compiled first into build/oleans (this needs the upstream file; set FC_840 to its path).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
: "${VALIDATOR_DIR:?set VALIDATOR_DIR to the validator checkout}"
: "${FC_840:?set FC_840 to formal-conjectures/FormalConjectures/ErdosProblems/840.lean}"
O="$ROOT/build/oleans"; mkdir -p "$O/FormalConjectures/ErdosProblems"
cd "$VALIDATOR_DIR"
lake env bash -c "
  LEAN_PATH=$O:\$LEAN_PATH lean --root=\$(dirname \$(dirname \$(dirname $FC_840))) -o $O/FormalConjectures/ErdosProblems/840.olean $FC_840 >/dev/null 2>&1
  LEAN_PATH=$O:\$LEAN_PATH lean --root=$ROOT/lean -o $O/AutoconvolutionUpper.olean $ROOT/lean/AutoconvolutionUpper.lean >/dev/null 2>&1
  echo olean_rc=\$?
  LEAN_PATH=$O:\$LEAN_PATH lean --root=$ROOT/lean $ROOT/lean/Bridge840AC.lean
  LEAN_PATH=$O:\$LEAN_PATH lean --root=$ROOT/lean -o $O/Erdos840.olean $ROOT/lean/Erdos840.lean >/dev/null 2>&1
  LEAN_PATH=$O:\$LEAN_PATH lean --root=$ROOT/lean $ROOT/lean/Bridge840.lean"
