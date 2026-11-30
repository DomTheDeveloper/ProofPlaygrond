#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -m pq_function_map

audit_output=$(mktemp)
trap 'rm -f "$audit_output"' EXIT
(
  cd ../../lean
  lake --wfail build RSA.FunctionMap
  lake env lean -DwarningAsError=true FunctionMapAudit.lean > "$audit_output"
  diff -u receipts/function-map.txt "$audit_output"
)
(
  cd ../../papers/sawtooth-search-v
  export SOURCE_DATE_EPOCH=1795996800 FORCE_SOURCE_DATE=1
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
  pdflatex -halt-on-error -interaction=nonstopmode paper.tex
)
