# Lean proofs and conjectures

[Generalized finite sieves and equation families](projects/generalized-sieve/README.md): 283 completed theorems in seventeen Std-only modules, covering preservation, shared signatures, exact arithmetic certificates, floor crossings, representative reconstruction, periodic aggregates, and explicit cost models. [Replay and source hashes](projects/generalized-sieve/receipts/verification.json) · [Axiom audit](projects/generalized-sieve/receipts/axioms.txt)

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
~~~

The default library pins Lean 4.35.0 and uses only its standard library. The original nine-module edition completed 12 build jobs. Its Audit.lean printed the axiom dependencies of the original 27 named theorems. [Build transcript](receipts/core-build.txt) · [Axiom report](receipts/core-axioms.txt)

| Module | Examples of its coverage |
| --- | --- |
| [GeneralizedFramework](RSA/GeneralizedFramework.lean) | Seventeen-module certified finite-sieve library: exact sharing, covered branches, integer equation families, finite submodularity, representative reconstruction, periodic aggregates, and explicit cost models. [Theorem guide and targeted replay](projects/generalized-sieve/README.md) |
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

The 48 historical project directories preserve 270 Lean source files. Different collections can contain versions of the same module. They retain their own import roots and toolchains. The catalogue links each collection to its paper, source hash and available historical verification. A trace match checks both the archived source and the compiled object against the original Lake build record. Original console output alone has a different evidentiary status. Five historical collections were also recompiled in fresh output directories, covering 40 source files. These cover restoration (14 files), product-hull companions (4), Pascal bounds (10), carry recurrences (8), and factoring-rate bounds (4). Of these, 25 also match earlier compiled-object records. [Fresh source-by-source receipt](receipts/fresh-historical-builds.json) · [Compiler output](receipts/fresh-historical-output.txt)

For a historical replay, prepare the matching environment under **environments/** using **lake update** and **lake exe cache get**. Build the pinned factoring engine target **Solution** for archives that import its modules. Build **FormalConjecturesForMathlib.Computability.Complexity** for the encoded-language definitions in the 4.33.1 profile. Then run **python3 replay.py** with a collection name from the catalogue. Omitting names requests the entire archive. Separate temporary output directories prevent identically named modules from different research stages from overwriting each other. A prepared installation can be supplied with RSA_LEAN_35 and RSA_LEAN_PATH_35, or the corresponding 33 and 19 suffixes.

Open research propositions appear as definitions of type Prop. The catalogue identifies any historical proof that uses native evaluation for a finite check. The count of source declarations includes earlier versions and private lemmas.

[Factoring and restoration study, with theorem locations and open search specifications](FACTORING-STUDY.md)

[Factoring exponent proofs, exact public rank and certification](projects/factoring-exponents/README.md)

[Tooth geometry, square forms and midpoint counts, with declaration names and proof status](TOOTH-FORMULAS.md).

[Pascal prediction and the RSA-280 certificate](pascal-prediction/) includes the 97-word row bound, two-word recovery, the modular midpoint check and the paper’s open uniform predictor. [Claim register](../artifacts/pascal-prediction/claims.md).
