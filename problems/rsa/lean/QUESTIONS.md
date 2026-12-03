# Claims and open questions

## Updated reverse-route proof boundary

The [carry-certificate extension](projects/reverse-carry-certificates/) proves
normalization and Euclidean transposition for the actual floor-sum specification,
gives a terminating Lean evaluator, and connects it to the existing exact
modular rectangle count. Its branch-aligned counter proves the `2*k+1` stage
bound for modulus at most `2^k`, including the symbolic 8192-bit corollary.
The extension also proves gcd carry spacing and the finite rectangle bound
for every binary radix width.

The remaining global question is how to select a useful residue cell or
rectangle with a uniform cost bound from `N` alone. Local carry counts,
modular counts and conditional singleton extraction do not supply that selector.
The Lean evaluator's correctness also does not certify a separate Python
implementation or provide a complete bit-machine complexity theorem.

The [directory audit](receipts/lean-directory-audit-20261202/) distinguishes
source scanning, compilation, axiom auditing and environment blockers.
Definitions of type `Prop` are research specifications, not unfinished theorem
proof terms.

## PN endpoint and block-recovery goals

[The PN claim register](projects/pn-recovery/CLAIMS.md) distinguishes theorems,
finite certificates, supplied-factor formulas, and remaining tasks. The actual
endpoint formula is proved for every `N ≥ 2`, and an endpoint recovers a proper
factor pair for every composite `N ≥ 2`. Six-interval powers and nine-interval
composition use supplied factors. The bounded estimate examples retain an
explicit upper bound of 255 on the larger factor.

[Questions.lean](projects/pn-recovery/PNRecovery/Questions.lean) states the uniform
exact endpoint and uniform endpoint-window targets without assuming them as
axioms. The abstract execution relation must still be connected to a concrete
computable bit machine. No existence proof for either uniform polynomial-time
program is given.

The concrete 63/40 parallel-width specification is proved by
`PNRecovery.ParallelWidth.adaptive_parallel_width`, including its executable
natural square roots.

The determinant-24 affine-hull theorem and the local four-point field obstruction
are checked. The all-moduli affine-index formula still needs prime-power lifting
and the CRT/lattice-index assembly. Exact signed floor sums, binary candidate
selection, and certified geometric reductions are proved; a complete adaptive
schedule, global coverage, quadratic-root extraction, and global bit-cost theorem
remain to be assembled.

[Sawtooth search questions, with quantified Lean definitions for uniform midpoint cost, scheduled moments, uniform L-value precision and prescribed-field incidence](projects/sawtooth-regulator/)

| Paper | Proved or measured | What remains |
| --- | --- | --- |
| Missing digits | The Exact Cover printer and canonical restoration are equivalent. The formal development includes equality of solution counts and polynomial printing and verification bounds in its explicit cost model. | The separately encoded Matsui NP-completeness propositions require an end-to-end complexity-library proof. The masked-prime existence variant on paper permits several prime lifts of one cover. |
| Middle bits | The paper proves the finite bound under its uniform, distinct, full-width prime law. Lean checks its cleared-denominator integer inequality. | Formalize the bilinear Fourier estimate, dyadic partition, external prime counts, and normalization in a single distributional theorem. |
| Prefix prediction | Compatible magnitude guesses improve on random compatible guesses for the either-factor score in the saved cohorts. The unrestricted-input network scored seven fewer designated-prime hits than its baseline. | Determine whether a specified efficient predictor improves the same named target on independently withheld prime populations at growing widths. |
| Sawtooth | Row-major indexing is unique. Complete tip comparisons group together distinct required answers. Witnesses and the counting ceiling quantify that ambiguity. | Find or rule out other efficiently computable public observations that distinguish enough rows. The tip-only proof cannot answer that broader question. |
| Product hulls | Two face/projection constructions give lower bounds for exact real extended formulations. The finite coordinate identities are machine-checked. | Formalize the asymptotic embedding with Bourgain, Linnik and the correlation-polytope theorem. Strengthening the exponent or fixing natural cofactor width in the public-prime variant would be new mathematical results. |
| Pascal | The balanced prime-pair formula and its quadratic equation are in the original Lean sources. Fixed erasures, adaptive queries, and coded questions have separate theorems. | Compute sufficiently many true count bits from an arbitrary full product at polynomial bit cost. A supplied word changes the input model. |
| Carries | A publicly computable causal predictor with fixed dimension and a fixed error budget gives a conditional reconstruction. The paper proves an obstruction for its fixed-memory local model; finite exponent laws concern joint digit relations. | Establish such a uniform promise for a suitably expressive causal model, or a stronger unrestricted impossibility. Joint exponent relations still leave the individual bit assignments ambiguous. |

## Formal specifications

[Questions.lean](RSA/Questions.lean) defines eight predicates and assumes none of them. The runtime specification couples a candidate divisor and its charged operations in a single evaluation. A full factoring proof would need to connect those charges to a concrete bit-machine execution. Count-word access describes correctness alone. Uniform carry errors names a model class and fixed budget. Fiber constancy describes information sufficient for exact recovery. Every empirical prefix comparison needs a common population and score.

The project establishes neither an unconditional worst-case polynomial-bit-time classical factorization algorithm nor a factorization of the published RSA-2048 integer.

## New formal closure: recurrences and modular dynamics

The [73-theorem certificate project](projects/reverse-multiplication-certificates/)
closes several concrete proof obligations:

- The affine product evaluator preserves its simultaneous invariant through
  every finite prefix, with an exact cumulative-wrap and quadratic product formula.
- The actual map on dyadic units has a proved inverse and preserves every lower
  congruence relation through arbitrary finite iteration.
- Matrix powers represent actual iterates; the dyadic displacement identity
  has a proved unit denominator and an exact divisibility equivalence.
- An actual dyadic iterate returns exactly when the corresponding power of two
  annihilates the orbit signature in the modular ring.
- The first scalar annihilation exponent determines the least period and all
  natural-number return times, including the fixed-point and time-zero cases.
- A common-residue prime-pair bucket has the exact finite candidate-list lower
  bound in the stated restricted signature model, with existential attainment.
- The historical bit exclusion has a separate algebraic kernel proof, valid
  for an entire product-residue class and free of native-evaluator axioms.

Still open in this extension: the valuation-based period specialization and
full orbit census, the stronger
orbit-index valuation law, refinement to executable bit-cost models, and a
uniform efficiently selected factor-revealing state from the full product.
The finite signature bound applies to its explicitly restricted observations;
it is not an impossibility theorem for arbitrary full-product algorithms.

## Sawtooth directions and carry studies

| Lean source | What it checks or specifies |
| --- | --- |
| [BranchQuestions](projects/branch-archive/BranchQuestions.lean) | Checked theorems for labelled transcript length and reconstruction, the impossibility of divisibility when the positive depth is smaller than q, row differences, and a single-threshold obstruction. PersistentBranchGain and EfficientExactDirection are open specifications, and CalibratedByGroup defines a finite evaluation criterion. |
| [MidpointWitness](projects/midpoint-witness/MidpointWitness.lean) | Integer witnesses for opposite midpoint directions. |
| [ToothLimit](projects/tip-collisions/ToothLimit.lean) | Shared observations, opposite branches, and the finite identity for the gain from revealing a group. |
| [BinaryMidpoint](projects/carry-reflection/BinaryMidpoint.lean), [PascalCarryBridge](projects/carry-reflection/PascalCarryBridge.lean), [SymmetricShift](projects/carry-reflection/SymmetricShift.lean) | Checked midpoint identities, Pascal reflection, and the symmetric fiber bijection. The [axiom audit](projects/carry-reflection/Audit.lean) lists the declarations checked in the original build. |

[Ten study reports, methods, score tables and full example transcripts](../artifacts/sawtooth/README.md)

[Open factoring models and paper-level proof obligations](projects/factoring-exponents/README.md)

[Tooth and midpoint claim register](TOOTH-FORMULAS.md) records the open uniform bit-cost specifications `FastPrefix` and `FastLevels`, the generic CRT/count-to-model proof obligation, and the status of the first-step and probability bounds.
