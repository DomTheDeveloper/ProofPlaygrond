# Displayed formulas and their Lean declarations

The numbering follows display order in [the Markdown edition](../../../papers/factoring-exponents/paper.md). The qualification in the last column specifies exactly what the declaration establishes. Inline identities and named proofs are indexed in [declarations.tsv](declarations.tsv).

| Display | Formula | Lean declaration | Scope |
|---:|---|---|---|
| 1 | Block doubling | [double_samples](../rank-and-work/OnePass.lean#L131) | Identity |
| 2 | Lagrange shift and convolution | [shiftedSample](Formulae.lean#L12) | Rational formula. Field interpolation is proved in BoundsAndSchedules. The composite-ring implementation checks each denominator. |
| 3 | Candidate count including the initial position | [increments](GapRates.lean#L14) | Bound for the number of increments. Add one for the first candidate. |
| 4 | Hybrid bit complexity | [hybridBitBound](Specifications.lean#L31) | Typed cost specification. The bit-operation argument and implementation tests are separate. |
| 5 | Geometric displacement | [slopeDisplacement](GapRates.lean#L47) | Expanded polynomial identity. UniformSweep proves the continuous covering obstruction. |
| 6 | Expected-time root prefactors | [sharpExpectedEnvelope](ExpectedEnvelope.lean#L101) | Sharp supremum for the continuous envelope. Applying it to an algorithm uses the source time hypothesis. |
| 7 | Normalized supremum inequality | [topPoint](ExpectedEnvelope.lean#L20) | Uniform upper bound. The same module constructs the matching lower witness. |
| 8 | Balanced coefficient triangle | [triangleSize](RankAndHints.lean#L18) | Enumerated domain and count. |
| 9 | Dirichlet window and center | [linearFormWindow](Formulae.lean#L22) | Rationalization and error bound. Existence of the rational approximation invokes the cited Dirichlet theorem. |
| 10 | Complete rows | [completedRowsSum](RankAndHints.lean#L67) | Exact evaluation of the clipped arithmetic sums. |
| 11 | Threshold comparison | [partialRowInteger](RankAndHints.lean#L106) | Universal, including ties. |
| 12 | First admissible column | [firstPartialIndex](RankAndHints.lean#L114) | Universal. fastCountCorrect verifies the resulting count against finite-set semantics. |
| 13 | Public congruences | [directionCongruences](Formulae.lean#L31) | Equality in every commutative ring, including residue rings. |
| 14 | Line curvature | [lineCurvature](Formulae.lean#L40) | Analytic expression. AffineBatches gives an independent derivative-free chord proof. |
| 15 | Size of a straight batch | [affineCapacity](Formulae.lean#L42) | Model expression. The spacings and finite error inequalities are in AffineBatches. |
| 16 | Number of affine batches | [affineGroups](Formulae.lean#L43) | Model expression. FiniteModels.straightBatchBarrier proves the cost consequence under the stated coverage bound. |
| 17 | Restricted ratio search work | [hintBudget](Formulae.lean#L44) | Normalized cost formula using the cited search and order algorithms. |
| 18 | Piecewise ratio exponent | [ratioBranches](RankAndHints.lean#L250) | All branches and their breakpoint. |
| 19 | Certified ratio interval | [publicInterval](BoundsAndSchedules.lean#L70) | Universal inequality under the equal-length envelope. |
| 20 | Mixed floor errors | [floorError](Formulae.lean#L47) | Strict error bound. RankAndHints.fourCorners gives the alternating product identity. |
| 21 | Vanishing relative time | [sixthRootAndLimitInN](RootCorollary.lean#L78) | Uniform integer-input thresholds at every fixed root. |
| 22 | One contraction step | [countingWidthStep](RootCorollary.lean#L6) | Actual counting construction with group terms. |
| 23 | Multiple rounds | [widthAfterRounds](RootCorollary.lean#L12) | Integer geometric bound including additive work. |
| 24 | Fermat midpoint displacement | [linearFormExcess](Formulae.lean#L17) | Exact rationalization. The candidate bound appears in GapRates. |
| 25 | Original machine rate | [quantitativeFactoring](../rates/MachineRate.lean#L130) | Discrete machine-time theorem. The original note simplifies the rate using the schedule. |
| 26 | Revised machine rate | [allLengths](../grid-cost/InputRate.lean#L126) | All-length theorem for the patched driver. |
| 27 | Three-element divisor counts | [prefixOracle](../contraction/TernaryPrefix.lean#L54) | Exact prefix recovery after removing trivial divisors. |
| 28 | Walsh basis | [basisGram](../contraction/TernaryBlock.lean#L67) | Signed Gram identity over the field. |
| 29 | Weight-layer rank | [layerRank](FiniteModels.lean#L37) | Finite formula together with the basis and tensor identities in the contraction project. |
| 30 | Eigenvalue at each frequency support | [eigenvalue](FiniteModels.lean#L38) | Characteristic-zero formula from the cited spectral result. The modulo-three tensor identities are proved locally. |
| 31 | Product of the ranks | [layerProduct](FiniteModels.lean#L41) | Exact product. The power bound uses the ordinary binomial coefficient bound. |
| 32 | Leading grid charge | [gridCharge](Formulae.lean#L54) | Cost expression. Integer numerical slope certificates are in SixthThreshold. |
| 33 | Iterated width coefficient | [widthCoefficient](Formulae.lean#L52) | Finite product. The old-grid envelope is in rates. |
| 34 | Rank-product lower bound | [rankProduct](../contraction/TernaryTradeoff.lean#L42) | Cauchy–Schwarz on a support, combined with the separately stated covering argument. |
| 35 | Asymptotic layer tradeoff | [layerSandwich](Formulae.lean#L61) | Finite bounds and layerRate. The optimization over all admissible decompositions is argued in the paper. |
| 36 | Uniform quartic envelope conversion | [quarticEnvelope](GapRates.lean#L51) | Exact inequality and equality case for the continuous envelope. |
| 37 | Quartic identity | [quarticIdentity](../contraction/TernaryTradeoff.lean#L48) | Ring identity. |
