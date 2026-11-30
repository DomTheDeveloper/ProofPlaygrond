#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${PYTHONOPTIMIZE:-}" && "${PYTHONOPTIMIZE}" != 0 ]]; then
  echo 'Reproduction requires enabled Python assertions.' >&2
  exit 1
fi
python3 -m pq_function_map
audit=$(mktemp)
typeset=$(mktemp -d)
trap 'rm -f "$audit"; rm -rf "$typeset"' EXIT
(
  cd ../../lean
  lake --wfail build RSA.FunctionMap RSA.FunctionMapResidues
  lake env lean -DwarningAsError=true FunctionMapAudit.lean > "$audit"
  diff -u receipts/function-map.txt "$audit"
)
(
  cd ../../papers/sawtooth-search-v
  export SOURCE_DATE_EPOCH=1795996800 FORCE_SOURCE_DATE=1
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$typeset" paper.tex > "$typeset/pass-$pass.txt" || {
      tail -30 "$typeset/pass-$pass.txt" >&2
      exit 1
    }
  done
  cp "$typeset/paper.pdf" paper.pdf
)
