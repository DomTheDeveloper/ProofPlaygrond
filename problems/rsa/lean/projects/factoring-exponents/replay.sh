#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
upstream=$(cd "${1:?supply a built checkout of SubexponentialDeterministicFactoring}" && pwd)
rev=c91cc3f4947caca8977e81a5d14244f73b5ae2b1
[[ $(git -C "$upstream" rev-parse HEAD) == "$rev" ]]
git -C "$upstream" diff --quiet "$rev" -- '*.lean'
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$upstream"
lake env bash -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean --version
  for module in RootCorollary GapRates RankAndHints FiniteModels ExpectedEnvelope BoundsAndSchedules UniformSweep AffineBatches Formulae Specifications Benchmarks Proth PrimeFixtures Questions AuditStudy; do
    echo "Checking $module"
    lean -j1 -R "$1" -o "$2/$module.olean" "$1/$module.lean"
  done
' _ "$src" "$build"
