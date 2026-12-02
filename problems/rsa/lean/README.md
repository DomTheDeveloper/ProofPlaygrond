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

[Quadratic residue counts, periods, and interval information](projects/quadratic-residue-structure/README.md): 79 completed public theorems in eight separate Mathlib modules, with 100 public declarations and four private helpers. Exact prime-field and CRT counts, full periods for odd squarefree unit parameters, exact interval decompositions, and incomplete character-sum identities have complete proofs. Equal full-cycle counts do not determine proper-prefix counts, including within the quadratic family modulo seven. [Replay and source hashes](projects/quadratic-residue-structure/receipts/verification.json) · [Bounded modular validation](projects/quadratic-residue-structure/receipts/bounded-checks.json). This independently pinned project does not change the Std-only library below.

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

`AuditAll.lean` discovers all theorem constants defined by its listed shared-core
modules and checks their transitive axiom dependencies. The recorded build at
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
