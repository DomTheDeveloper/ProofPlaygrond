import RSA.CutoffArithmetic
import RSA.CutoffEvaluator
import RSA.HurwitzPrefixRank
import RSA.ImplicitRank
import RSA.FixedCutoffReach
import RSA.Isolation1000
import RSA.MidpointInformation
import RSA.WindowGeometry

#print axioms HurwitzCutoff.belowBoth
#print axioms HurwitzCutoff.betweenPrimes
#print axioms HurwitzCutoff.aboveBoth
#print axioms HurwitzCutoff.sumDiscriminant
#print axioms HurwitzCutoff.tailFromLocalCounts
#print axioms HurwitzCutoff.uniqueRoundedInteger
#print axioms HurwitzCutoff.finalErrorBelowHalf
#print axioms HurwitzCutoff.Evaluator.conductorNumerator
#print axioms HurwitzCutoff.Evaluator.dyadicGeometric
#print axioms HurwitzCutoff.Evaluator.midpointError
#print axioms HurwitzCutoff.Evaluator.orbitIdentity
#print axioms HurwitzCutoff.Evaluator.squareWitness
#print axioms HurwitzCutoff.Evaluator.prefixComparison

#print axioms HurwitzCutoff.Evaluator.inputDivisorResidue
#print axioms HurwitzCutoff.Evaluator.completePeriodsCoverHalf

#print axioms HurwitzPrefixRank.wrappedPair
#print axioms HurwitzPrefixRank.wrappedList
#print axioms HurwitzPrefixRank.singletonCertificate

#print axioms SawtoothImplicitRank.prefixReflection
#print axioms SawtoothImplicitRank.reflectedParity
#print axioms SawtoothImplicitRank.singletonParity
#print axioms SawtoothImplicitRank.decodedPeriod
#print axioms SawtoothImplicitRank.twoListSize
#print axioms SawtoothImplicitRank.fourListSize
#print axioms SawtoothImplicitRank.cutoff53Size

#print axioms SawtoothFixedCutoff.nonsquare
#print axioms SawtoothFixedCutoff.commonSquare
#print axioms SawtoothFixedCutoff.rejectedAt257
#print axioms SawtoothFixedCutoff.fixture66
#print axioms SawtoothFixedCutoff.fixture108
#print axioms SawtoothFixedCutoff.obstruction66
#print axioms SawtoothFixedCutoff.obstruction108

#print axioms SawtoothIsolation1000.tailProducts
#print axioms SawtoothIsolation1000.rejectionFraction
#print axioms SawtoothIsolation1000.fourDraws
#print axioms SawtoothIsolation1000.familyBudget
#print axioms SawtoothIsolation1000.simultaneousBudget
#print axioms SawtoothIsolation1000.panelCutoff359
#print axioms SawtoothIsolation1000.conductorProduct
#print axioms SawtoothIsolation1000.conditionalCutoff

#print axioms SawtoothMidpointInformation.minimumTradeVolume
#print axioms SawtoothMidpointInformation.weightedFixed
#print axioms SawtoothMidpointInformation.weightedSimultaneous

#print axioms SawtoothWindowGeometry.gapIdentity
#print axioms SawtoothWindowGeometry.ratioIdentity
#print axioms SawtoothWindowGeometry.ratioBound
#print axioms SawtoothWindowGeometry.balancedBound
#print axioms SawtoothWindowGeometry.weightedSquare
#print axioms SawtoothWindowGeometry.curvatureIdentity
#print axioms SawtoothWindowGeometry.oddSquareEight
#print axioms SawtoothWindowGeometry.weightedResidue
