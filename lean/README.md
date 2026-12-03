# Master mathematics research in Lean

By **Dom the Developer**.

This is the common proof and conjecture entry point for the RSA research papers,
ATLAS, generalized sieves, sawtooth/Hilo, bitmaps, graph representations,
compression, transformations and reverse multiplication.

**Start with [better.lean](better.lean) for the main efficiency questions and
[Master.lean](Master.lean) for the active import graph.** An unresolved question
is a definition of type `Prop`, never an added mathematical axiom or an unfinished
theorem presented as a result.

The baseline integrated check, before the frontier extension, freshly compiled
**123 modules** and audited **2,035 public
theorem declarations**, with exact returned-name coverage. See the
[verification summary](audit/master/summary.json),
[complete receipt](audit/master/verification.json), and
[searchable theorem index](audit/theorem-index.json). These are declaration
counts, including helper lemmas and reused foundations, rather than counts of
independent discoveries.

The [frontier audit](FRONTIER-AUDIT.md) adds a finite-cover contraction theorem,
a direct polynomial-to-real-L implication, and a source-based comparison with
current factoring bounds. Its [targeted verification](audit/frontier/verification.json)
distinguishes newly compiled modules from baseline objects whose source and
object hashes were checked. That first frontier extension checked **125 modules** and
**2,050 public theorem declarations**, all included in the successful final axiom
audit. The polynomial special case no longer needs the general open
discrete-to-real bridge.

The subsequent [constructive boundary study](CONTRACTION-BOUNDARY.md) adds
explicit cardinality-layer and singleton covers, exact mixing surplus,
first-owner disjointization, optimal aggregate integer budgets, and a sharp
low-cap threshold. It includes exhaustive integer experiments and closed Lean
examples. Its [separate receipt](audit/contraction-boundary/verification.json)
records that historical Master snapshot and distinguishes baseline reuse from
new compilation. That check passed with **130 modules**, **2,096 public
theorem declarations**, and exact returned-name coverage.

The [foundation extension](BETTER-FOUNDATIONS.md) subsequently proves the general
analytic bridges and strengthens the actual-machine efficiency contracts. Its
receipt describes its own import snapshot, rather than every later addition.

The [rigidity extension](CONTRACTION-RIGIDITY.md) adds a sharp size-dependent
mixing bound, optimal-cover rigidity, sharp integer-budget gaps, and the exact
two-piece cap at three coordinates. Its **four modules and 41 public theorem
roots passed individual Lean checks**. Two combined Master builds were
externally terminated, and the execution environment then became unavailable.
**The complete current Master integration remains unverified.** The
[transcribed verification summary](audit/rigidity/verification-summary.json)
records observed individual results, exact recovered source hashes, and the
failed integration attempts; it is not a successful integrated-build receipt.

## Reading the evidence

The [result map](RESULTS.md) records what each theorem actually proves and the
hypotheses it retains. [The source crosswalk](SOURCE-CROSSWALK.md) connects the
sieve, bitmap and graph developments to their sources. The [ATLAS source map](ATLAS_SOURCE_COVERAGE.md)
tracks the recurrence and moment results. [The paper inventory](audit/paper-inventory.json)
covers every TeX paper in the RSA subtree at the recorded source commit.

There are three distinct evidence categories:

- **Master imports and their verification scope:** source in the active import
  graph, with compiler, file hashes and axiom reports in [audit](audit/).
  Read each receipt's exact scope. Individual module checks do not certify a
  later complete integration; the rigidity extension currently has that gate open.
- **Preserved source:** the [archive](archive/rsa/) contains all 483 RSA Lean
  sources found at the pinned repository snapshot, plus their available build
  configuration. Copying a historical file does not certify that file, its
  dependencies or its informal claims.
- **Open obligations:** algorithm existence, missing public-input constructions,
  unproved model coverage, source claims not yet ported, and asymptotic bridges
  remain explicit questions. Their presence does not add facts to Lean's logic.

The source snapshot is `5a551c3e328ff432b8ea5e566426f34a97748a98`.
Historical duplicate declarations and concatenated transport files are not
counted again as distinct new results.

## What “efficiency” means here

The input length is the length of the canonical binary encoding of `N`.
`better.lean` quantifies over one fixed finite-control bit-machine before all
inputs. Its transition relation is allowed bounded access to its stacks and
bounded output per step. A proposed result must prove correct halting executions
and bound their lengths. An arbitrary function accompanied by a claimed cost is
insufficient.

The agenda distinguishes a smaller leading constant in literal real
`L_N[1/3,c]`, a smaller `L` exponent, polynomial bit time, linear bit time, and
speedup over a named correct baseline. The reference `c³ = 64/9` is a fixed
conventional GNFS comparison target, not a proved runtime guarantee for GNFS or
a claim that it identifies the latest best algorithm.

First-answer cost includes contiguous build, setup, online and verification
phases. Repeated-query accounting shares preprocessing only where the actual
execution model permits it. The generic pattern questions require a correct
implementation of the declared input/output relation. Negative results about a
restricted representation are kept separate from negative results about every
machine.

Query counts, structural graph events, list visits and arithmetic-operation
counts are labelled separately from machine bit time. Supplied factors, supplied
factor sums, supplied labels and supplied oracles remain visible hypotheses.

## Reproduce the active checks

The master package pins Lean 4.35.0 and mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
cd lean
lake update
lake exe cache get
lake build Master
lake env python3 check_master.py --target Master --output /tmp/math-master-audit
```

`check_master.py` compiles only the requested local import closure, writes fresh
objects outside the source tree, scans it for forbidden proof shortcuts, and
prints axioms for its public named theorems. Its `--lean` and
`--dependency-path` options support a prepared pinned environment. It does not
compile the entire repository or silently import the historical archive.

An interrupted run can use `--resume` with the same output directory. Reuse
requires matching compiler, pin-file, source, object and transitive local
dependency fingerprints. The axiom audit still runs again. External dependency
artifacts must match the pinned packages; the prepared environment's nine
dependency commits are recorded in [dependency-pins.json](audit/dependency-pins.json).
The cache driver has a separate [12-case regression receipt](audit/checker-resume-regression.json).

Isolated projects under [projects](projects/) retain their separate entry points
and original toolchains. Their receipts specify whether a result was freshly
compiled or checked using hash-matched previously compiled dependencies.

## Honest completion boundary

An inventory is not a claim that every sentence of every paper has been
formalized. In particular, measured timing tables, inferred OEIS matches,
prime-ratio density arguments, and a global optimality claim require the
specific additional obligations recorded in the result map. No polynomial or
linear general factoring algorithm is asserted by this consolidation.
