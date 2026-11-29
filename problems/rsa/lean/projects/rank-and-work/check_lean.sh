#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "${1:?supply the path to the built Rudich-Rousseau project}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$repo"
rev=$(git rev-parse HEAD)
if [[ $rev != c91cc3f4947caca8977e81a5d14244f73b5ae2b1 ]]; then
    echo "Reference checkout was c91cc3f4947caca8977e81a5d14244f73b5ae2b1" >&2
fi
lake env bash -eu -c '
    export LEAN_PATH="$2:${LEAN_PATH:-}"
    lean --version
    for name in OnePass WeightedNetwork; do
        lean -j1 -R "$1" -o "$2/$name.olean" "$1/$name.lean"
    done
' _ "$study" "$out"
