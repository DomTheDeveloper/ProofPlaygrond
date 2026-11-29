#!/usr/bin/env bash
# Check a checkout to which the included patch has been applied.
set -euo pipefail
release="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "${1:?supply the path to the patched checkout}" && pwd)"
pin=c91cc3f4947caca8977e81a5d14244f73b5ae2b1
cd "$repo"
[[ "$(git rev-parse HEAD)" == "$pin" ]] || { echo "The checkout must use $pin" >&2; exit 1; }
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
# Compare versioned Lean sources with the distributed patch.
git diff --no-ext-diff --binary "$pin" -- '*.lean' > "$out/actual.patch"
cmp "$release/../../../artifacts/factoring-exponents/grid-cost/driver.patch" "$out/actual.patch"
lake build Solution > "$out/build.log" 2>&1 || { tail -80 "$out/build.log"; exit 1; }
tail -1 "$out/build.log"
printf '%s\n' 'import Mathlib.Analysis.SpecialFunctions.Pow.Real' 'import Mathlib.NumberTheory.ArithmeticFunction.Misc' > "$out/Dependencies.lean"
run_lean() {
  lake env bash -eu -c 'export LEAN_PATH="$1:${2:+$2:}$LEAN_PATH"; shift 2; exec lean "$@"' _ "$out" "${MATHLIB_OLEAN_DIR:-}" "$@"
}
if ! run_lean "$out/Dependencies.lean" > "$out/deps.log" 2>&1; then
  lake build +Mathlib.Analysis.SpecialFunctions.Pow.Real +Mathlib.NumberTheory.ArithmeticFunction.Misc
fi
run_lean --version
for name in FactoringConvergence FactoringCost MachineRate SharpLog GridBarrier InputRate AbundanceDirection; do
  echo "Checking $name"
  run_lean -R "$release" -o "$out/$name.olean" "$release/$name.lean" 2>&1 | tee -a "$out/audit.log"
done
python3 - "$out/audit.log" <<'PY'
import re
import sys
from pathlib import Path
lines = Path(sys.argv[1]).read_text()
required = {"Factoring.Aux.exists_good_six", "Factoring.Convergence.allLengths",
            "Factoring.Convergence.machineAndTerminal", "Factoring.Convergence.gridBarrier",
            "Factoring.Convergence.calibratedDirection", "Factoring.Convergence.terminal2048",
            "Factoring.Convergence.semiprimeSearch", "Factoring.Convergence.gapFromSum"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", lines):
    found = {a.strip() for a in axioms.split(",") if a.strip()}
    if not found <= allowed:
        raise SystemExit(f"Unexpected axioms for {name}: {found-allowed}")
    required.discard(name)
if required:
    raise SystemExit(f"Missing audited results: {sorted(required)}")
print("Axiom audit passed.")
PY
python3 "$release/../../../code/factoring-exponents/grid-cost/check_counts.py"
