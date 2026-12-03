# Lean proofs and conjectures

## Common master entry point

Use the root [master Lean project](../../../lean/) for the current consolidation, [Master.lean](../../../lean/Master.lean) for its checked imports, and [better.lean](../../../lean/better.lean) for the main efficiency questions. The [result map](../../../lean/RESULTS.md) distinguishes active proofs from preserved historical projects. The editions below retain their original locations and toolchain histories.

## PN endpoints, bounded estimates, and certified blocks

The [PN recovery project](projects/pn-recovery/) contains **306 checked public
theorems** and formalizes the actual PN
endpoint and factor recovery, complete forward/backward cycles, six-interval
powers and nine-interval composition, exact residue and Euclidean floor-sum
counting, binary strip-candidate extraction, determinant-24 geometry, and
computed block certificates, and the full 63/40 parallel-width guarantee. It includes the three bounded residue calculations
and kernel-checked original table and selected 40-bit endpoint.

The [claim register](projects/pn-recovery/CLAIMS.md) states the hypotheses and
remaining obligations. The [verification receipt](projects/pn-recovery/receipts/verification.json)
records a fresh ordinary Lake build, every public declaration's axiom audit,
and exact source hashes. Factor-size promises and supplied-factor interval
coordinates are explicit. A uniform polynomial-bit-time endpoint evaluator
and a complete global solver/runtime theorem remain open.

## Carry certificates, Euclidean evaluator and directory audit

The [carry-certificate project](projects/reverse-carry-certificates/) adds
60 public theorems: exact product/carry and integral-square equivalences,
gcd-compressed carry counts at every binary width, and a verified Euclidean
floor-sum evaluator connected to the existing modular rectangle count.
Its aligned stage counter proves at most 16,385 recursive stages per floor-sum
call for a modulus at most `2^8192`.

The [directory audit](receipts/lean-directory-audit-20261202/) inventories all
445 tracked Lean paths at its pinned baseline (444 regular sources and one
symbolic link), distinguishes source scanning from
compiler checks, and records remaining environment and integration gaps.
The historical `ExactCountBit` certificate now uses ordinary kernel `decide`
with its original theorem statement preserved. Historical receipts continue
to describe their original source versions.

The shared library's new [AuditAll.lean](AuditAll.lean) checks all theorem
constants by defining module, including private and generated helpers. It
closes the 18 public-theorem omissions in the earlier manual audit lists.

```sh
lake --wfail build RSA
lake env lean AuditAll.lean
```

The stage bound counts recursive calls, not individual bit operations. A
polynomial-cost global selector of an ordinary factor from `N` remains open.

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

The main [RSA.lean](RSA.lean) entry point now includes the complete shared
[bounded-recovery formalization](RSA/BoundedRecovery/README.md), with
**172 public theorems: 151 additions and 21 ported arithmetic certificates**.
Four summary theorems are defined directly in the main file.

- Exact recovery by both finite reference procedures from **`N` alone**, under
  the same-width odd-prime promise; the modular inverse is constructed.
- First-answer square-test domination of the 128-wheel over parity filtering,
  exact periodic counts, and fixed-wheel linear-distance bounds.
- Explicit separated-ratio lower bounds on the actual N-only reference scan's
  square-test work, together with affine row and dyadic-tree count bounds.
- The published arithmetic-model complexity envelopes, with explicit constants.

[Verification receipt](receipts/bounded-recovery.json) ·
[Full axiom audit](BoundedRecoveryAudit.lean) ·
[Reproduce](verify_bounded_recovery.py) ·
[Paper and PDF](../papers/reverse-route-speed/)

The arithmetic charges do not certify operational costs for the Lean or Python
programs. The finite correctness specifications, operation counts, and declared
model are distinguished explicitly. Historical timings, wheel-table construction
and prior-work attribution remain separate evidence. The
[original standalone 21-theorem project](projects/reverse-route-speed/) and
[its historical receipt](../artifacts/reverse-route-speed/formal/lean-verification.json)
are preserved. The [code](../code/reverse-route-speed/) and
[fixed experiments](../artifacts/reverse-route-speed/) are bounded below
`2^32`; no polynomial-time or cryptographic-scale recovery is claimed.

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

## Generalized sieves and quadratic-residue projects

[Generalized finite sieves and equation families](projects/generalized-sieve/README.md): 337 completed public theorems in twenty Std-only modules, with 437 public named declarations and nine private helpers. The package covers certified filtering and costs, sharp shared-coordinate collision thresholds, exact discriminant support, and complete raw residue-period classification. [Replay and source hashes](projects/generalized-sieve/receipts/verification.json) · [Axiom audit](projects/generalized-sieve/receipts/axioms.txt)

[Quadratic residue counts, periods, and interval information](projects/quadratic-residue-structure/README.md): the original eight-module subset recorded 79 public theorems, 100 public declarations and four private helpers. The expanded twenty-three-module package is mapped in [the source catalogue](CATALOG.md), with 220 public theorems, 273 public declarations and fifteen private helpers. Exact prime-field and CRT counts, full periods for odd squarefree unit parameters, exact interval decompositions, and incomplete character-sum identities have complete proofs. Equal full-cycle counts do not determine proper-prefix counts, including within the quadratic family modulo seven. [Replay and source hashes](projects/quadratic-residue-structure/receipts/verification.json) · [Bounded modular validation](projects/quadratic-residue-structure/receipts/bounded-checks.json). This independently pinned project does not change the Std-only library below.

The complete-list length bounds require explicit enumeration outputs. The adaptive oracle lower bound requires exactness for all arbitrary Boolean predicates in a finite deterministic query-tree model; it does not bound structured quadratic evaluators, randomized methods, or factoring time.

The [external proof and rate-audit source map](projects/generalized-sieve/SOURCES.md#completed-explicit-rate-audit) separately records 29 theorems and 42 public declarations: 20 theorems/33 declarations in `ExternalRateAudit`, and nine theorems/nine declarations in `ExternalThresholdGrowth`. The latter bounds the growth of a particular sufficient cutoff, not a necessary input threshold or actual running time. [Growth replay](projects/generalized-sieve/receipts/external-growth-verification.json). Both audits are outside the package totals above.

[Certified sawtooth search, real-quadratic regulators, and unconditional midpoint bands](projects/sawtooth-regulator/)

[Factor-error formulas, proofs and the case 21 certificate checks](projects/factor-error/README.md)

[Certified midpoint exclusions and signed measurements](projects/signed-midpoints/README.md)

[Theorem and source catalogue](CATALOG.md) · [Open questions, by paper](QUESTIONS.md) · [Declaration locations](declarations.tsv) · [Original project manifest](projects.json) · [Build evidence](receipts/)

## Verify the shared edition

With Elan installed, run these commands from this directory.

~~~sh
lake build
lake env lean Audit.lean
lake env lean BoundedRecoveryAudit.lean
lake env lean ToothAudit.lean
lake env lean AuditAll.lean
~~~

`AuditAll.lean` discovers all theorem constants whose defining module is RSA
or begins with RSA., including private and generated helpers, and checks their
transitive axiom dependencies. Both the bounded-recovery and generalized-sieve
imports are included; selection does not depend on a fixed module list. The recorded build at
the [fixed replay baseline](receipts/2026-12-02-audit/REPORT.md) checks
**825 theorem constants**, including private and generated helpers; this is
distinct from the count of public mathematical results. Later additions to the
shared entry point require a new audit count.

The default library pins Lean 4.35.0 and uses only its standard library. The original nine-module edition completed 12 build jobs. Its Audit.lean printed the axiom dependencies of the original 27 named theorems. [Build transcript](receipts/core-build.txt) · [Axiom report](receipts/core-axioms.txt)

| Module | Examples of its coverage |
| --- | --- |
| [GeneralizedFramework](RSA/GeneralizedFramework.lean) | Twenty-module certified finite-sieve library. The terminal `exact_discriminant_not_periodic` rules out a positive global period for an exact natural-index squareness test when `0 < multiplier * N`. [Theorem guide and targeted replay](projects/generalized-sieve/README.md) |
| [QuadraticPeriods](RSA/QuadraticPeriods.lean) | Exact integer quadratic translation criterion. For every positive modulus, the raw residue sequence `(x² - 4K) % m` has least positive period `m/2` if `4 ∣ m`, and `m` otherwise. Boolean square-residue acceptance can have a smaller period. |
| [DiscriminantSupport](RSA/DiscriminantSupport.lean) | For `K > 0`, integer squareness of `s² - 4K` implies `−(K+1) ≤ s ≤ K+1`, with the endpoints attained. No positive global exact period exists; `K = 0` and the constantly false tail are handled separately. |
| [SharedCoordinateInjectivity](RSA/SharedCoordinateInjectivity.lean) | For positive coprime natural `p,q` and positive row product `M`, a distinct coordinate collision requires `M ≥ 2pq`, sharply. The separate two-row fibre bound does not bound the total row list or scan overlap. |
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

## Function maps and residue crossings

- [Prime-Pair Function Map](RSA/FunctionMap.lean) · [Paper](../papers/pq-function-map/) — Fixed-polynomial classification and rounded-norm recovery when N and an additional observation are supplied; no fast N-only evaluator is claimed.

- [Sawtooth Search V: A Map of 100 Functions of p and q](RSA/FunctionMapResidues.lean) · [Paper](../papers/sawtooth-search-v/) — A finite 100-row reconstruction map, local sum and gap residues, and explicit inverse inputs. The residue identities do not recover unknown factors.

- [Residue Crossings and the Factor Sum](projects/residue-crossings/) · [Paper](../papers/residue-crossings/) — The formal companion records 60 theorems and 70 audited declarations covering characters, CRT, two-squares criteria, and fixed-residue ambiguity.

[Residue-crossing declaration map](projects/residue-crossings/THEOREMS.tsv).
