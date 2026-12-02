# Reverse Multiplication, Exact Counts, and Factoring Equivalences

By **Dom the Developer**.

This Lean project formalizes the reverse multiplication bit graph, weighted
projections, exact slice counters, and their relationship to factor recovery.
It also records precise open efficiency questions. General polynomial-time
classical factoring is not proved by this project.

The project belongs in the repository's main `lean/` tree at
`lean/projects/reverse-prime-graph`. It is independently buildable with the same
Lean 4.35.0 and mathlib revision used by the master research project.

## Verification snapshot

**239 theorem declarations in 13 modules passed the complete import and axiom audit.**
Lean 4.35.0 checked the submitted proof sources with warnings treated as errors.
The exact declaration lists, source hashes, and dependency sets are in
[verification/verified.json](verification/verified.json). The machine-readable
[result map](coverage.json) distinguishes checked theorems from remaining targets.

## Read the result correctly

There are three evidence categories:

1. **Kernel-checked theorems.** These have complete proof terms and are listed
   in `Audit.lean` and the verification record.
2. **Written results with unfinished formalization.** The original argument is
   preserved in `paper-results-v5.txt`; any remaining formal statement is a
   definition of type `Prop`. A statement in Lean is not a proof of it.
3. **Open research questions.** Polynomial or linear graph recovery, strict
   separation from factoring, and a speedup over a specified reference remain
   explicit propositions. Neither their positive nor negative answers are assumed.

There are no admitted proof bodies or new mathematical axioms. The axiom audit
allows only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
Native-compiler proof shortcuts are not used.

## Is this better than factoring, or the same problem?

### Complete endpoint recovery is the same problem

`Equivalence.AcceptedEndpoints` checks prime, ordered endpoints; a product-width
bound; and the multiplication congruence at every relevant prefix. It does not
put the exact product equality into the definition. `prefixes_force_product`
proves that the final congruence plus the width bound forces that equality.

`graphWithin_iff_factorsWithin` then proves an exact equality of specifications:
for every fixed finite-control bit-machine and every time bound, its successful
endpoint-recovery executions are precisely its factoring executions, with the
same trace lengths. This uses the compact endpoint encoding. Printing an entire
expanded graph is a different output task.

Consequently `polynomial_graph_iff_factoring` and `linear_graph_iff_factoring`
are checked equivalences. The existence of such a machine is still open.
The negative polynomial statements are also equivalent.

### Exact prefix counts and factor recovery reduce to each other

For distinct primes p > q, `exactCount (p*q) t` counts nontrivial ordered
factor pairs whose smaller factor is at most t. Lean proves that this count is
exactly `if q <= t then 1 else 0`.

Given the factors, answering that count takes a comparison. Conversely, the
executable `bisect` procedure recovers q using exactly n threshold queries when
N < 2^n, and `recoverPair` then returns (N/q,q). The correctness and query bounds
are checked for an arbitrary exact oracle, not only for a particular finite-set
implementation. The finite-set specification itself is not an efficient oracle.

### A cumulative product counter is at least as strong as factoring

`cumulative_difference` uses the SAME candidate box at thresholds N and N-1.
Their difference equals the exact factor count. `cumulative_counter_recovers_pair`
combines this with bisection and proves recovery using 2n counter calls.

The reverse reduction from factoring just N to evaluating all cumulative
product counts is not supplied. Do not infer an equivalence for the full counter
from the equivalence for its adjacent difference.

### A true weighted value suffices for factor recovery

`WeightedSlice.weightedCandidates` is an executable decoder. Given nonzero
integer weights alpha,beta and the true L=alpha*p+beta*q, it uses an integer
square root and signed integer divisions to construct at most two pairs.
Lean proves that the true pair is included. The verified candidate set filters
by exact multiplication and has proved soundness and completeness.

This supplies the arithmetic reduction. Polynomial overhead additionally uses
polynomial bounds on coefficient/input lengths and the bit costs of integer
arithmetic. That machine-level refinement is not asserted as an already checked
Turing-machine theorem.

### Finding good weights does not supply the true weighted value

The projection objective counts congruence-aligned values inside the smallest
interval enclosing a rectangle's projection. It can count empty slices; it is
not the number of factor pairs. The optimizer chooses coefficients, while the
factor-containing projected value can remain unknown.

The three-variable integer-linear feasibility reduction is formalized. The
written polynomial-time argument applies Lenstra's fixed-dimension theorem:
[original paper](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf).
Lenstra's algorithm and its complete bit-cost refinement are not imported as an
axiom. `Frontier` records that remaining formalization target explicitly.

## What the modules prove

- `BitGraph`: multiplication expansion, exact bit lifts and their two choices,
  raw and normalized block carries, projected carry preservation, product-fibre
  cardinality, exact dyadic layer width, and semiprime endpoint classification.
- `Projection`: finite aligned-value counts, floor formulas, exact cutoffs,
  three-variable integer-linear encoding, scaling and interval dominance,
  signed axes, opposite-parity domination, all-integer minimum reduction,
  and canonical coefficient reductions. It also proves a universal strict
  example: every integer one-weight direction has count at least two, while
  (3,-1) has count one.
- `WeightedSlice`: signed discriminants; line and progression descriptions;
  integer-square-root boundaries; exact AP interval and square-threshold
  counters for positive, negative, and zero steps; exact weighted slice counts;
  the injection into product layers; adjacent count differences; and the
  constructive at-most-two-candidate decoder.
- `ScaleBounds`: the exact sharp minimum over every nonzero integer direction
  for m=s^2, s=2^k, R=s+1, H=0, a=b=m. The minimum is s+1, attained by
  (s-1,-1). This is a limitation of this local candidate-slice objective, not
  a lower bound for general factoring.
- `OracleSearch`: executable bisection, its correctness, and its exact query count.
- `ExactCount`: unique ordered factor counts, threshold recovery of both factors,
  cumulative-count differences, and the 2n-query reduction.
- `MachineModel`: finite control, three bit stacks, bounded access and output per
  transition, halting traces, and uniqueness of deterministic halting executions.
- `Equivalence`: endpoint graph/factoring equivalences at arbitrary runtime bounds,
  polynomial and linear existence equivalences, their negative counterpart,
  and impossibility of being strictly faster than every correct factorer when
  the candidate itself is included in that class.
- `CostAccounting`: build/setup/online/verification phases are actual contiguous
  execution traces. First-answer cost includes all phases. A counterexample
  refutes inferring faster execution from fewer states alone.
- `OutputLowerBound`: explicit factors contain at least as many total bits as
  their product input, giving input_length <= 2*steps in this output model.
- `Frontier`: precise open complexity questions and pending machine refinements.
- `RemainingTargets`: the general closed-grid cardinality m+3 is proved for
  every positive modulus and coprime multiplier. The density and deduplicated
  canonical-menu cardinality statements are exact pending formalization targets.
- `SweepBound`: the scalar model satisfies c^2*N < T^3 for every positive
  c,N,m. Applying that model to an actual traversal retains the graph-density
  and execution-accounting obligations.

All statements retain their actual hypotheses. In particular, uniqueness/count
reductions use a distinct-semiprime promise, while many algebraic lemmas hold
for arbitrary integers. The output lower bound is specific to the stated bit
machine; the projection lower bound is specific to the stated local objective.

## Build and inspect the evidence

```bash
cd lean/projects/reverse-prime-graph
lake exe cache get
python3 verify.py
```

`verify.py` generates the complete import and axiom-audit entry points, builds
with warnings treated as errors, checks every public theorem's axiom dependencies,
and writes a fresh local verification record. The pinned release evidence is in
`verification/verified.json` and `verification/axioms.log`.

An optional direct-compiler mode is provided for environments with an already
pinned dependency cache. Its caller supplies LEAN_PATH. The release record states
which backend was actually used. Verification times measure proof checking,
not factoring performance.

The project can be required as a local Lake dependency by the master project,
then imported using `import PrimeGraph`. This avoids copying theorem declarations
or silently mixing toolchains. The independent package is the complete checked
unit in this pull request; it does not claim that another unmerged master branch
has already imported it.

## Performance evidence and remaining obligations

The retained v5 experiment was capped at 32-bit inputs. It reduced graph visits
from 23,290 to 18,603 across 565 verified inputs, but did not establish a stable
elapsed-time speedup. Those measurements are historical empirical evidence,
not universal Lean runtime theorems. This formalization adds no cryptographic-size
factoring experiment.

The graph equivalence does not prove an algorithm is efficient. The local
optimizer's polynomial existence argument does not bound the number of states or
slices a global search must process. The sharp-family theorem shows that a uniform
polynomial bound on this local aligned-slice count cannot hold across all states.
Aggregate counting and direct selection can still be investigated.

Remaining work includes a uniform global counter or direct factor-state selector,
a bit-machine refinement of the arithmetic reductions and local ILP algorithm,
and a complete formal cost model for the paper's broad-box full-sweep bound.
The original density and menu-cardinality arguments are preserved with their
formalization status, rather than silently promoted to checked theorems.

## Provenance

The original v5 written results are preserved in `paper-results-v5.txt`.
The finite-control model reuses the design of the master Lean research contracts;
this project's namespace and proofs are checked independently. The comparison
statements use one fixed finite machine before quantifying over all inputs, so
an input-dependent advice table cannot be supplied as an uncharged function.

The mathematical identities and the external fixed-dimension integer programming
theorem are not claimed as new discoveries. The theorem map and verification
records identify the exact formal work added here.
