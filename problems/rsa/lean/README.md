# Lean proofs and conjectures

## Exact recurrences and modular orbit certificates

The new [certificate project](projects/reverse-multiplication-certificates/)
adds **73 public theorems**, with a fresh isolated build, **130 theorem constants
audited**, zero warnings, and standard logical axioms only. It proves arbitrary
finite affine-row recurrences, the actual reversible dyadic map and its inverse,
congruence preservation through every iterate, the matrix formula for actual
dyadic displacements with proved unit denominators, the exact return criterion
at every power-of-two time, least periods and all return times under scalar
annihilation hypotheses, and the exact finite
signature candidate-list bound. A separate algebraic kernel proof establishes
and generalizes the historical bit statement. The archived native-evaluation
proof remains unchanged.

[Source hashes and audit receipt](projects/reverse-multiplication-certificates/verification/receipt.json)
· [Compiler and axiom output](projects/reverse-multiplication-certificates/verification/compiler.log)
· [Directory-wide coverage and remaining gaps](receipts/2026-12-02-audit/REPORT.md)

The fixed-baseline directory replay verifies **433 of 444 regular source files**
(421 unchanged and 12 repaired), plus the unchanged source symlink. The
[coverage report](receipts/2026-12-02-audit/REPORT.md) lists all eleven remaining
source gaps and separates source compilation from axiom-audit coverage.

The matrix-to-iterate bridge and the period/return-time consequences of scalar
annihilation are now proved. The valuation-based orbit census, executable cost
refinements, and a uniform efficient factor selector remain separate obligations.

## Faster Bounded Factor Recovery

The separate [Lean 4.35.0 project](projects/reverse-route-speed/) adds
**21 public arithmetic and invariant theorems**, with an
[integrated verification receipt](../artifacts/reverse-route-speed/formal/lean-verification.json).

- [AffineScan.lean](projects/reverse-route-speed/AffineScan.lean): six theorems for exact local affine residue, operand, product, and accumulator updates.
- [DifferenceSquares.lean](projects/reverse-route-speed/DifferenceSquares.lean): fifteen theorems for classical difference-of-squares certificates, midpoint coordinates, parity, incremental gaps, a safe stop bound, and sound residue exclusion.

The [code](../code/reverse-route-speed/) and
[fixed experiments](../artifacts/reverse-route-speed/) compare faster
affine-row traversal and a separate classical Fermat residue-wheel control
through 32 product bits, passing only `N` to each solver. The full Python
loops, wheel-table construction, and timings are separate computational
evidence. No polynomial-time or cryptographic-scale factor recovery is
claimed.

## Euclidean Descent in Reverse Multiplication

The [paper](../papers/reverse-route-blocks/) has a separate Lean 4.35.0
[project](projects/reverse-route-blocks/) with **43 new public theorems**.
The [integrated receipt](../artifacts/reverse-route-blocks/lean-verification.json)
records all axiom audits, frozen source hashes, and the ordinary Lake build.

- [AffineCount.lean](projects/reverse-route-blocks/AffineCount.lean) and [AffineMoments.lean](projects/reverse-route-blocks/AffineMoments.lean): exact finite-list count and moment formulas, with conditional singleton extraction.
- [ProductWindows.lean](projects/reverse-route-blocks/ProductWindows.lean) and [BlockRectangles.lean](projects/reverse-route-blocks/BlockRectangles.lean): narrow product-window certificates and their connection to the actual multiplication-block map.
- [ScanGeometry.lean](projects/reverse-route-blocks/ScanGeometry.lean): a specific equal-grid envelope update fixes exact products and otherwise advances by one grid step under its stated hypotheses.

The [code and experiments](../code/reverse-route-blocks/) separately evaluate
exact affine rectangle counting and direct selection of the least compatible
witness through 4096-bit coordinate precision. All 4,042 fixed small `N`-only controls
recover their factors. The Lean proofs do not certify the Euclidean
implementations or their running times. No 4096-bit factorizer or
polynomial-cost global selector is claimed.

## Completed reverse-route scaling project

[Precision Doubling and the Cost of Reverse Multiplication](../papers/reverse-route-scaling/)
adds **196 public theorems: 128 degree, 37 routing, and 31 precision**, all
compiled and axiom-audited in the separate Lean 4.35.0
[scaling project](projects/reverse-route-scaling/).
The [integrated receipt](../artifacts/reverse-route-scaling/lean-verification.json)
records exact source hashes and the ordinary Lake build.

- [OddPartnerDegree.lean](projects/reverse-route-scaling/OddPartnerDegree.lean): the actual all-width degree law, end to end, with its 8192-bit corollary.
- [FourBitTopObstruction.lean](projects/reverse-route-scaling/FourBitTopObstruction.lean) and [FourBitTopRemedy.lean](projects/reverse-route-scaling/FourBitTopRemedy.lean): the four-bit top-slot code-14 shortest-route obstruction and exact 64-edge repair.
- [BlockLifting.lean](projects/reverse-route-scaling/BlockLifting.lean), [BlockFormula.lean](projects/reverse-route-scaling/BlockFormula.lean), and [NewtonPartner.lean](projects/reverse-route-scaling/NewtonPartner.lean): exact modular-compatible block families, the affine doubling formula, and supplied-operand Newton evaluation.

The [verifier](projects/reverse-route-scaling/verify.py) checks this standalone
project; it is separate from the shared edition below. Measurements through
8192-bit precision concern the modular partner of a supplied odd operand.
An efficient uniform factor selector from `N` alone remains open.

## Other projects

[Certified sawtooth search, real-quadratic regulators, and unconditional midpoint bands](projects/sawtooth-regulator/)

[Factor-error formulas, proofs and the case 21 certificate checks](projects/factor-error/README.md)

[Certified midpoint exclusions and signed measurements](projects/signed-midpoints/README.md)

[Theorem and source catalogue](CATALOG.md) · [Open questions, by paper](QUESTIONS.md) · [Declaration locations](declarations.tsv) · [Original project manifest](projects.json) · [Build evidence](receipts/)

## Verify the shared edition

With Elan installed, run these commands from this directory.

~~~sh
lake build
lake env lean Audit.lean
lake env lean ToothAudit.lean
lake env lean AuditAll.lean
~~~

`AuditAll.lean` discovers all theorem constants defined by its listed shared-core
modules and checks their transitive axiom dependencies. The recorded build at
the [fixed replay baseline](receipts/2026-12-02-audit/REPORT.md) checks
**825 theorem constants**, including private and generated helpers; this is
distinct from the count of public mathematical results. Later additions to the
shared entry point require a new audit count.

The default library pins Lean 4.35.0 and uses only its standard library. The original nine-module edition completed 12 build jobs. Its Audit.lean printed the axiom dependencies of the original 27 named theorems. [Build transcript](receipts/core-build.txt) · [Axiom report](receipts/core-axioms.txt)

| Module | Examples of its coverage |
| --- | --- |
| [CoverageCore](RSA/CoverageCore.lean) | Exact Gauss reduction, full-family row-window coverage and recovery of the original factor pair. [Axiom report](receipts/coverage-core.txt) |
| [CongruenceOfSquares](RSA/CongruenceOfSquares.lean) | The shared final step of every sieve (QS/CFRAC/MPQS/SIQS/NFS): from `N ∣ (x−y)(x+y)` with `N ∤ (x±y)`, the value `gcd(x−y, N)` is a proper nontrivial divisor (`1 < gcd < N`). The extraction half; the algebraic identity is in ToothIdentities. [Axiom report](receipts/congruence-of-squares.txt) |
| [Restoration](RSA/Restoration.lean) | Target-digit identity and uniqueness in the two-selector instance. |
| [MiddleBits](RSA/MiddleBits.lean) | Selected counts and the exact inequality corresponding to the central information bound. |
| [PrefixScores](RSA/PrefixScores.lean) | Inclusion–exclusion, named and either-factor hits, and exact recorded score differences. |
| [Sawtooth](RSA/Sawtooth.lean) | Indistinguishability, the numerical row census and the last large-width arithmetic step. |
| [ProductHulls](RSA/ProductHulls.lean) | Packed Boolean products, the exposing diagonal and uniqueness of addresses. |
| [Pascal](RSA/Pascal.lean) | Consequences of the half-count identity; the general count proof is in the historical HalfRow module. |
| [Carries](RSA/Carries.lean) | Uniqueness of the column digit and outgoing carry, and symmetry of joint observations. |
| [FiniteEvidence](RSA/FiniteEvidence.lean) | The exact small row collision, the optimal binary observation cell, persistence of a wrong head, and the public-prime example. |
| [Questions](RSA/Questions.lean) | Eight explicit propositions about unresolved generalizations and their hypotheses. |

## Historical source

The historical collections retain their original archive inventories and verification records. Current source-by-source counts are in the [directory replay report](receipts/2026-12-02-audit/REPORT.md). Different collections can contain versions of the same module. They retain their own import roots and toolchains. The catalogue links each collection to its paper, source hash and available historical verification. A trace match checks both the archived source and the compiled object against the original Lake build record. Original console output alone has a different evidentiary status. An earlier replay recompiled five historical collections in fresh output directories, covering 40 source files. These cover restoration (14 files), product-hull companions (4), Pascal bounds (10), carry recurrences (8), and factoring-rate bounds (4). Of these, 25 also match earlier compiled-object records. [Fresh source-by-source receipt](receipts/fresh-historical-builds.json) · [Compiler output](receipts/fresh-historical-output.txt)

For a historical replay, prepare the matching environment under **environments/** using **lake update** and **lake exe cache get**. Build the pinned factoring engine target **Solution** for archives that import its modules. Build **FormalConjecturesForMathlib.Computability.Complexity** for the encoded-language definitions in the 4.33.1 profile. Then run **python3 replay.py** with a collection name from the catalogue. Omitting names requests every catalogued historical collection. Nested Lake projects are excluded from a parent's replay and retain their own configurations. Separate temporary output directories prevent identically named modules from different research stages from overwriting each other. A prepared installation can be supplied with RSA_LEAN_35 and RSA_LEAN_PATH_35, or the corresponding 33 and 19 suffixes. Grid-cost instead requires **RSA_GRID_COST_REPO**, pointing to the exact patched Lean 4.35.0 engine described by its replay script; the older 4.33.1 label remains as historical metadata.

Open research propositions appear as definitions of type Prop. The catalogue identifies any historical proof that uses native evaluation for a finite check. The count of source declarations includes earlier versions and private lemmas.

[Factoring and restoration study, with theorem locations and open search specifications](FACTORING-STUDY.md)

[Factoring exponent proofs, exact public rank and certification](projects/factoring-exponents/README.md)

[Tooth geometry, square forms and midpoint counts, with declaration names and proof status](TOOTH-FORMULAS.md).

[Pascal prediction and the RSA-280 certificate](pascal-prediction/) includes the 97-word row bound, two-word recovery, the modular midpoint check and the paper’s open uniform predictor. [Claim register](../artifacts/pascal-prediction/claims.md).
