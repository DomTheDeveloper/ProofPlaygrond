#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake env bash -euo pipefail -c '
  lean --version
  proof_output="$PWD/.lake/build/lib/lean"
  mkdir -p "$proof_output"
  export LEAN_PATH="$proof_output:$LEAN_PATH"
  for module in AntiprimeCore AntiprimeProbability Chain DyadicArithmetic OrderArithmetic ArbitraryBudget CoveredGroups FiniteBudgetLaw PublicBounds BudgetThreshold MinimumBudget FirstSuccess EisensteinBudget EisensteinProbe Obstruction CRTWitness HardFamily MomentBound FixedDivisor Pocklington ModPowCert CertifiedWitness WitnessResidues Verified4096 Audit; do
    echo "Checking $module.lean"
    lean -j1 -DwarningAsError=true -o "$proof_output/$module.olean" "$module.lean"
  done
'
