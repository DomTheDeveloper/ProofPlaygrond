#!/usr/bin/env bash
set -euo pipefail
study_dir="$(cd "$(dirname "$0")" && pwd)"
repo_dir="$(cd "${1:?Supply the path to the built upstream project}" && pwd)"
cd "$repo_dir"
expected_rev=c91cc3f4947caca8977e81a5d14244f73b5ae2b1
if [[ "$(git rev-parse HEAD)" != "$expected_rev" ]]; then
    echo "The reference build used $expected_rev." >&2
fi
out_dir="$(mktemp -d)"
trap 'rm -rf "$out_dir"' EXIT
lake env bash -eu -c '
    export LEAN_PATH="$2:${LEAN_PATH:-}"
    lean --version
    for module in BitRoots SixthThreshold TernaryBlock TernaryTensor TernaryTradeoff TernaryPrefix TernaryMachineInput; do
        lean -j1 -R "$1" -o "$2/$module.olean" "$1/$module.lean"
    done
' _ "$study_dir" "$out_dir"
python3 "$study_dir/../../../code/factoring-exponents/contraction/ternary_spectrum.py"
c++ -O3 -std=c++20 "$study_dir/../../../code/factoring-exponents/contraction/optimal_order.cpp" -o "$out_dir/optimal_order"
python3 "$study_dir/../../../code/factoring-exponents/contraction/check_widths.py" "$out_dir/optimal_order"
