#!/usr/bin/env bash
# Usage: bash verify.sh /path/to/built/SubexponentialDeterministicFactoring
set -euo pipefail

study_dir="$(cd "$(dirname "$0")" && pwd)"
repo_dir="$(cd "${1:?Supply the path to the built upstream repository}" && pwd)"
expected_rev=c91cc3f4947caca8977e81a5d14244f73b5ae2b1
cd "$repo_dir"
if [[ "$(git rev-parse HEAD)" != "$expected_rev" ]]; then
    echo "The study uses upstream commit $expected_rev." >&2
    exit 1
fi

out_dir="$(mktemp -d)"
trap 'rm -rf "$out_dir"' EXIT
lake env bash -eu -c '
    export LEAN_PATH="$2:${LEAN_PATH:-}"
    lean --version
    for module in FactoringConvergence FactoringCost MachineRate LeafSupport; do
        echo "Checking $module"
        lean -R "$1" -o "$2/$module.olean" "$1/$module.lean"
    done
' _ "$study_dir" "$out_dir"
python3 "$study_dir/../../../code/factoring-exponents/rates/check_counts.py"
