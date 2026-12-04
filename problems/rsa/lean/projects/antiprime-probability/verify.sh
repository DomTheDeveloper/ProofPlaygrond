#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-all} in
  all) modules="AntiprimeCore AntiprimeProbability Chain DyadicArithmetic OrderArithmetic ArbitraryBudget CoveredGroups FiniteBudgetLaw PublicBounds BudgetThreshold MinimumBudget FirstSuccess EisensteinBudget EisensteinProbe Obstruction CRTWitness HardFamily MomentBound FixedDivisor Pocklington ModPowCert CertifiedWitness WitnessResidues Verified4096 Audit GeneralSieve SieveSelection ModularSieve SumCRT SumLift ExponentSieve DivisorTests BlockSieve RectangleSieve RectanglePolynomial FermatWindow TraceSieve ResidueWindow SumSieve PrimeSumBridge PrimeLift SieveComputability StageConstants SumSieveExample SieveAudit WeightedFermat WeightedGap DoubleMidpoint MultiplierCollision SumExponent SumPeriod AffineCover SparseCover PopulationTransfer PublicCoverAudit MultiplierGate ScaleSelector RoundedAnchor Envelope DepthUpper WeightSelectionAudit SparseTree SparseCells FirstCheckpointCover ConstructiveRecovery AllSemiprimes RationalLane ConstructiveSieveAudit RankCover RankRecovery RectangleCost RankMenuArithmetic RankedCoverAudit" ;;
  sieves) modules="AntiprimeProbability GeneralSieve SieveSelection ModularSieve SumCRT SumLift ExponentSieve DivisorTests BlockSieve RectangleSieve RectanglePolynomial FermatWindow TraceSieve ResidueWindow SumSieve PrimeSumBridge PrimeLift SieveComputability StageConstants SumSieveExample SieveAudit" ;;
  public-covers) modules="BlockSieve RectangleSieve FermatWindow WeightedFermat WeightedGap DoubleMidpoint MultiplierCollision SumExponent SumPeriod AffineCover SparseCover PopulationTransfer PublicCoverAudit" ;;
  weights) modules="FermatWindow WeightedFermat DoubleMidpoint MultiplierCollision MultiplierGate ScaleSelector RoundedAnchor Envelope DepthUpper WeightSelectionAudit" ;;
  constructive) modules="FermatWindow WeightedFermat DoubleMidpoint MultiplierCollision ScaleSelector RoundedAnchor Envelope DepthUpper SparseTree SparseCells FirstCheckpointCover ConstructiveRecovery AllSemiprimes RationalLane ConstructiveSieveAudit" ;;
  ranked) modules="BlockSieve RectangleSieve RankCover RankRecovery RectangleCost RankMenuArithmetic RankedCoverAudit" ;;
  *) echo "Usage: bash verify.sh [all|sieves|public-covers|weights|constructive|ranked]" >&2; exit 2 ;;
esac
lake env bash -euo pipefail -c '
  lean --version
  proof_output="$PWD/.lake/build/lib/lean"
  mkdir -p "$proof_output"
  export LEAN_PATH="$proof_output:$LEAN_PATH"
  for module in $1; do
    echo "Checking $module.lean"
    lean -j1 -DwarningAsError=true -o "$proof_output/$module.olean" "$module.lean"
  done
' bash "$modules"
