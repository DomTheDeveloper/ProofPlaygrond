# Source mapping and formal scope

This register accompanies the completed generalized-sieve formalization. A mathematical identity, a correctness theorem, a cardinality formula, and an algorithmic complexity theorem are different claims. The entries identify which ones have kernel-checked representatives in this project.

## Repository results

The existing-source inspection used repository base `fe1b7856cc0a01d0fa47400feb771a05ed0cd810`. The verification record stores hashes of the sources that were freshly replayed.

| Family | Existing formal evidence | New completed connection | Boundary |
| --- | --- | --- | --- |
| Weighted quadratic rows | `RSA.CoverageCore.weighted_discriminant` and `weighted_factorisation`; freshly replayed. | `EquationFamilies` proves shared polynomial functions, coordinate differences, polarization, and power recurrences. `ArithmeticCertificates` supplies row pullbacks. | Sharing the polynomial at a common argument does not identify weighted coordinates or geometric regions. |
| Full row-window family | `full_family_coverage`, `radius_spec`, `true_witness_decodes`, `full_family_recovery`; freshly replayed. | The generic sieve requires explicit completeness and branch coverage; finite coverage counts respect overlaps. | Completeness of an arbitrary compressed selection and its efficient construction are not implied. |
| Ratio and balanced-window inequalities | `SawtoothWindowGeometry.ratioBound`, `balancedBound`, and `weightedResidue`; freshly replayed. | Exact denominator-cleared stationary-distance identity. | Real logarithms, inverse hyperbolic functions, analytic width estimates, and asymptotic coverage bounds are not formalized here. |
| Spectral finite-ring count | Separate [Mathlib source](../../../papers/spectral-cancellation/lean/SpectralCancellation.lean): `SpectralCancellation.shifted_count` and `semiprime_decoder`. | No new proof of this count is claimed. | The count theorem is genuine, but an efficient evaluator is a different requirement. This separate project was inspected, not freshly replayed in this build. |
| Collision, conic, Dedekind decoders | Same separate source: `collision_decoder`, `mixed_conic_decoder`, `dedekind_decoder`, and `norm_mul`. | General sum/product reconstruction and dependence of symmetric powers are now available in the Std project. | These decoder statements do not formalize every underlying collision count, character-sum identity, or Dedekind reciprocity formula. |
| Paired floor cancellation | [Paper](../../../papers/paired-cancellation/paper.md); the spectral source contains a remainder-column lemma. | `FloorCrossing` proves the short-step identity. `VariableFloorCrossing` generalizes it to point-dependent positive denominators and arbitrary signed increments, and proves half-open and closed endpoint criteria. Zero-total exclusion explicitly requires nonnegative increments. | Root-sum interchange, prime-power root counts, full reflected bands, and a fast evaluator of the remaining carry sum are separate from these theorems. |
| Subgroup-period claims | [Erratum](../../../papers/floor-sum-barrier/erratum.md); `RSA.SubgroupSumBarrier` has specific closed instances. | The generic framework does not import a universal obstruction. | Even-order image subgroups can give exact cancellation. Closed numeric examples do not prove a universally quantified subgroup theorem. |
| Shared multiplier catalogues | Equal products in weighted algebra. | `SharedSignature` proves exact deduplication. `RedundantFilters` and `GeneralizedFramework` additionally prove actual predicate-call nonincrease for stable first-occurrence sharing and exact savings for redundant-test removal. | Keys must determine the complete predicate on the same input. Distinct weighted-row pullbacks are not identified by their coefficient product alone. Preparation, bit costs, and geometric coverage require their own accounting. |
| Overlapping exclusion regions | Finite union logic. | `FiniteCoverage` proves exact union/overlap identities and diminishing marginal gains. | No greedy approximation factor, variable-cost optimizer, or infinite-domain coverage theorem is asserted. |
| Symmetric equation families | `EquationFamilies` contains power-sum recurrences and unordered-pair determination. | `SymmetricNormalForm` proves equality for arbitrary swap-invariant functions and an executable invariant-based evaluator for supplied finite symmetric-basis expressions. | The sum and product are supplied inputs. No efficient construction of an unknown sum, canonical syntax theorem, or automatic representation theorem for arbitrary polynomials is claimed. |
| Observation-dependent filters | Generic necessary-condition semantics. | `ObservationFibres` proves preservation of fibres under derived observations and impossibility of separation for an explicitly aliased genuine/false pair within the restricted observation model. | Derived values may still be computationally useful; this is not a general factoring or computation lower bound. |
| Finite representative compression | Explicit finite domains and observation fibres. | `FiniteCompression` proves complete fibre reconstruction with exact list equality and one predicate call per distinct representative. | The representative map and compatible test are supplied. A singleton label identifies a fibre; goodness of the label requires a separate premise. Reconstruction still processes the original domain. |
| Periodic finite aggregates | Repeated-block and quotient/remainder identities. | `PeriodicAggregate` proves exact range representation and a concrete cached evaluator with exactly `min(n,d)` supplied-value calls for a certified positive period. `GeneralizedFramework.exact_discriminant_not_periodic` proves that exact positive-product discriminant squareness cannot meet the global positive-period premise. | Modular necessary conditions, finite windows, and eventually constant tails remain different cases. Function internals and arithmetic bit costs remain outside the counter. |
| Nonuniform filter costs | The prior unit-call evaluator. | `WeightedPredicateCost` accumulates supplied nonnegative candidate-dependent charges, proves exact removal savings, and proves stable sharing cannot increase declared work. | Charge validity as bit operations or elapsed time is separate; equal Boolean behavior alone does not establish equal costs. |
| Weighted representative compression | Exact fibre reconstruction and nonnegative list charges. | `WeightedCompression` combines exact output with declared-work nonincrease when representatives belong to the original domain, or when their charges are pointwise bounded by original charges. | Correct acceptance and fewer calls alone do not imply smaller work; a formal outside-representative counterexample demonstrates the missing condition. |
| Construction and reuse | Explicit resource ledger. | `ReuseAccounting` proves exact uniform and heterogeneous savings thresholds and a sequential query-stage space formula. | Cost entries require implementation justification. Peak accounting excludes construction workspace, concurrency, and accumulated retained outputs. |
| Raw quadratic residue periods | Expansion of a translated quadratic over the integers. | `QuadraticPeriods` proves the exact criterion $m\mid2Ah$ and $m\mid Ah^2+Bh$. For $s^2-4K$ modulo positive $m$, the least positive period is $m/2$ when $4\mid m$ and $m$ otherwise. | The sequence consists of raw residue values. A Boolean square-residue predicate can have a shorter period, including period one. This is not a lower bound on every modular filter or algorithm. |
| Exact discriminant support | Integer squares and parity. | `DiscriminantSupport` proves that $K>0$ and square $s^2-4K$ imply $\lvert s\rvert\le K+1$, with the endpoint attained. It rules out every positive global translation period for exact acceptance. | Acceptance inside the interval is not asserted. At $K=0$ every coordinate is accepted; beyond the positive-product endpoint the predicate is constantly false. No factoring complexity bound follows. |
| Fixed-product coordinate collisions | Existing sum/product and weighted-coordinate identities. | `SharedCoordinateInjectivity` classifies collisions for positive coprime $p,q$: distinct rows with positive common product $M$ and equal weighted coordinate require $M\ge2pq$. The threshold is attained, and the fixed-coordinate fibre has at most two distinct rows even without coprimality. | The injectivity threshold needs positive product and coprimality; coefficient rows are natural numbers. Distinct true coordinates do not imply disjoint scan intervals or rule out common-argument evaluation reuse. |

The source [CongruenceOfSquares.lean](../../RSA/CongruenceOfSquares.lean) also proves a proper-divisor conclusion under its full divisibility and nontriviality hypotheses. This project does not weaken those hypotheses. In particular, truncated natural subtraction must not be treated as unconditional modular equality.

## Published and preprint context

The following primary sources were checked for the scope distinctions relevant to this library. Bibliographic inclusion is not a claim that the entire paper has been formalized.

| Source | Relevant result | Formalization status here |
| --- | --- | --- |
| David Harvey, [*An exponent one-fifth algorithm for deterministic integer factorisation*](https://arxiv.org/abs/2010.05450), 2020. | A deterministic factoring algorithm with a proved $N^{1/5+o(1)}$ bit-operation bound. | The new work proves generic necessary-condition and equation-family infrastructure. It does not formalize this algorithm or its exponent. |
| David Harvey and Markus Hittmeir, [*A log-log speedup for exponent one-fifth deterministic integer factorisation*](https://arxiv.org/abs/2105.11105), 2021 preprint. | A rigorous bound $O(N^{1/5}\log^{16/5}N/(\log\log N)^{3/5})$. | Existing repository full-family coverage is freshly replayed. The complete published algorithm and bit-complexity proof are not imported or re-proved here. |
| Jonathon Hales and Ghaith Hiary, [*A generalization of Lehman's method*](https://doi.org/10.1007/s11139-024-00959-7), 2024. | Generalized $r$-power divisor methods; the discussion of Lehman's method already groups candidates through $k=ab$. | The polynomial-level sharing rule is formalized. It should not be described as a newly discovered factoring principle. The higher-power algorithms and approximation bounds are not formalized here. |
| Yiming Gao, Yansong Feng, Honggang Hu, and Yanbin Pan, [*On Factoring and Power Divisor Problems via Rank-3 Lattices and the Second Vector*](https://eprint.iacr.org/2025/1004), revised 2025. | Refined complexity bounds using rank-three lattice methods, including a logarithmic improvement in the balanced semiprime case. | The new library contains no rank-three reduction implementation or proof of these bounds. |
| David Harvey and Markus Hittmeir, [*Deterministic methods for finding elements of large multiplicative order*](https://arxiv.org/abs/2601.11131v2), 2026. | Removes a target-order threshold from a large-order-element subproblem. | This is an auxiliary algorithmic result. The appearance of $N^{1/6}$ in the prior threshold is not a new general factoring exponent theorem. No large-order algorithm is formalized here. |
| Pantelimon Stănică, [*Improved deterministic integer factorization by quadratic-image sieving*](https://arxiv.org/abs/2611.06580v1), November 2026 preprint. | The abstract claims the bound $N^{1/5}\exp(-(\log(4/3)/50+o(1))\log N/\log\log N)$ using arithmetic restrictions on quadratic images. It distinguishes its unconditional factoring claim from a separate GRH-conditional trace-selection claim. | Abstract-level scope review only. The full proof, algorithm, and complexity bound have not been independently audited or formalized in this project. |
| Chris Umans and Siki Wang, [*A number-theoretic conjecture implying faster algorithms for polynomial factorization and integer factorization*](https://arxiv.org/abs/2511.10851), 2025. | Structured divisor-cover conjectures would imply stronger algorithmic bounds, including a conditional one-sixth exponent consequence. | A generic `Complete` or `BranchCover` premise does not discharge the paper's quantitative construction conjecture. No such conjecture is introduced as an axiom. |
| Xinjie He and Amit Sahai, [*Refuting a Conjecture of Umans and Wang on Arithmetic-Progression Divisor Covers*](https://arxiv.org/abs/2608.06681), 2026. | Refutes a specified one-dimensional arithmetic-progression version; expressly leaves the higher-rank conjecture outside its conclusion. | This lower bound is not formalized here. Its scope must remain restricted when comparing coverage families. |
| Isaac Rudich and Louis-Martin Rousseau, [*Deterministic Factoring in Time $N^{o(1)}$*](https://hexagonmath.org/2610.00600v1), October 2026; [external Lean repository](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring). | Claims one uniform finite machine computing the minimum prime factor in time $N^{o(1)}$. | Independently replayed at the exact revision below. The terminal theorem and axiom audit pass; the external strict-warning build fails on existing warnings. This is a separate external result, not a new theorem or imported algorithm in the Std-only library. |

## Completed external proof audit

The separate repository was checked at revision
`c91cc3f4947caca8977e81a5d14244f73b5ae2b1`, with Lean 4.35.0 and its pinned
Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The terminal theorem has the quantifier order

\[
\exists M\;\forall k\ge1\;\exists C_k\;\forall n,
\qquad T_M(n)\le C_k\,2^{\lfloor n/k\rfloor}.
\]

Here the same machine is chosen before every rate parameter and input length.
Its target is `Nat.minFac`, and its input and output use Mathlib's fixed binary
encoding. The machine has finitely many stacks, labels and internal states;
the additional `FiniteAlphabets` condition requires every stack alphabet to be
finite. The time field is linked to actual evaluation, ending with the encoded
answer on the designated output stack. The literal cost counts Mathlib TM2
macro-transitions through fixed finite statement bodies.

The completed checks are recorded separately:

- [Statement and semantics audit](receipts/external-statement-audit.json): seven
  normalized source declaration comparisons match, 145 local modules are
  reachable from `Solution`, and the placeholder-bearing `Challenge` module is
  excluded. The reachable local code contains none of the scanned forbidden
  proof tokens. The receipt identifies the exact definitions inspected and
  their hashes. An elaborated-environment comparator was not run.
- [Kernel replay receipt](receipts/external-kernel-replay.json): the Solution
  target compiled, direct `lake env lean Solution.lean` exited zero, and the
  [eight-declaration axiom audit](receipts/external-axioms.txt) used only
  `propext`, `Classical.choice` and `Quot.sound`.
- [Strict build result](receipts/external-build-summary.txt):
  `lake --wfail build Solution` exited one because 89 dependency modules emitted
  1,349 deprecation or lint warnings. The reported failed targets exactly match
  the warning-bearing modules; the only error-prefixed message is the final
  build-failed summary. This gate is recorded as failed. No warning was fixed,
  suppressed or omitted from that classification.

For reproduction, prepare that external checkout and its pinned dependencies,
then run these commands **inside the external project**, with the matching
toolchain. The last path points to this project's independent audit file.

```sh
lake --wfail build Solution
lake env lean Solution.lean
lake env lean /absolute/path/to/generalized-sieve/ExternalAudit.lean
```

At the inspected revision the first command is expected to report the warning
failure above, while the latter two succeed. Do not substitute the external
default build, which also includes the intentionally unproved Challenge file.

This initial replay establishes acceptance of the stated theorem in the inspected
Lean model. The terminal statement alone does not expose the constants $C_k$;
the follow-up below extracts effective witnesses from the proof bodies. Neither
replay supplies a practical crossover, a machine implementation, or a factoring
benchmark. In particular, substituting an input-dependent $k$
does not permit ignoring the accompanying $C_k$. The full list of prime factors
is not the exported output target. `SqrtLogLogConjecture` is a definition of a
proposition, not a proved theorem; auditing that definition's axioms does not
prove the proposition. No external algorithm implementation or Mathlib
dependency has been added to the Std-only RSA project.

### Completed explicit rate audit

[ExternalRateAudit.lean](ExternalRateAudit.lean) supplies **20 additional proved
theorems and 13 definitions** in a separate audit namespace. All 33 declarations
were independently replayed and axiom-audited against the same pinned external
checkout. The file itself emits no warnings or errors; the upstream strict-build
warning failure remains recorded separately. See the
[verification receipt](receipts/external-rate-verification.json) and
[complete axiom transcript](receipts/external-rate-axioms.txt).

The source-body inspection shows that the witnesses in the uniform argument
are effective. In particular, its geometric threshold has the explicit choice
$\ell=552(a+1)$. The new `geometric_threshold` theorem verifies that choice.
The audit replaces the existential packaging of the level estimates with
explicit arithmetic thresholds and proves

\[
k\ge1,\quad n\ge L_k
\quad\Longrightarrow\quad Zu(n)\le\lfloor n/k\rfloor,
\qquad
L_k=Kb(48,\max\{X(k),1\})^{40}.
\]

Here `X = exponentThreshold` is an explicit maximum of the checked component
thresholds. The variable $n$ and cutoff $L_k$ are **binary input lengths**.
`Zu_le_of_explicit_threshold` is the checked terminal theorem. Defining

\[
P(k)=\sum_{j<L_k}Zu(j)
\]

gives the checked all-input estimate
$Zu(n)\le\lfloor n/k\rfloor+P(k)$ in `Zu_le_div_add_explicit`.
No finite-prefix sum was numerically enumerated.

The literal source-cost coefficient and degree are also checked:

\[
c_*=200(4\cdot4096^{100})^4,
\qquad
B(n)=c_*\bigl(2^{16Zu(n)+127}+1\bigr)^{2408}.
\]

`source_cost_literal`, `inflated_exponent_requirements`, and
`source_cost_le_majorant` connect this expression to the imported instrumented
source evaluator under its stated state-index hypothesis. They do not execute
that evaluator on any input. With

\[
H(k)=16P(16k)+127,
\qquad
C_B(k)=c_*2^{2408(H(2409k)+1)},
\]

`source_majorant_rate` proves $B(n)\le C_B(k)2^{\lfloor n/k\rfloor}$.
`compiled_majorant_rate` propagates this bound through the existing polynomial
simulation majorant for supplied fixed compilation constants, using an explicit
`compiledConstant` expression. Those syntax-dependent constants were not
numerically evaluated.

This sharpens the audit conclusion: **effective witnesses are present; the
remaining quantitative issue is the sharpness and size of their bounds.** One
checked component threshold already contains $24^{80696k}$. Independent exact
integer arithmetic confirms $c_*=25\cdot2^{4811}$, a 4,816-bit integer. These
are properties of the proved upper-bound expressions, not lower bounds on the
machine's actual running time. The square-root-log conjecture remains unproved.

To reproduce the complete new audit, run inside the pinned external checkout:

```sh
lake env lean /absolute/path/to/generalized-sieve/ExternalRateAudit.lean
```

The new source attributes the adapted proof reasoning to the upstream project
and preserves its Apache-2.0 license. It imports the existing formal model;
no factoring implementation was copied or extracted into the Std library.

### Arithmetic structure of Boolean modular acceptance

The separate [quadratic-residue structure project](../quadratic-residue-structure/README.md)
formalizes the finite-field accepted count, CRT product cardinality, explicit
enumeration-size bounds, and a complete period theorem for odd squarefree
moduli with unit parameters. Its Mathlib dependency is pinned independently
of the Std-only library. These classical algebraic results close a specific
short-period premise; they do not impose a general storage or time lower bound
on implicit representations or arbitrary arithmetic evaluators.

## Status of the result

The delivered Lean theorems are complete proofs of finite filtering and reconstruction, exact integer identities, certificate transport, finite overlap accounting, supplied-period aggregation, sharp arithmetic period/support/collision restrictions, and explicitly defined call and declared-work models. They provide no new general fast-factoring theorem. Broader analytic and asymptotic statements remain external mathematical claims rather than silently trusted Lean assumptions.
