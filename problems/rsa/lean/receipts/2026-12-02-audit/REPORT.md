# Lean proof extension and directory replay

By **Dom the Developer**. Verification date: **2026-12-02**.

## New mathematical results

The [certificate project](../../projects/reverse-multiplication-certificates/)
adds **73 public theorems in eight mathematical modules**. A fresh isolated
compilation and a complete audit of **130 theorem constants**, including
private and generated helpers, passed with **zero warnings**. The only axiom
dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Public theorems | What is established |
| --- | ---: | --- |
| `AffineScanRecurrence` | 16 | Simultaneous row invariants, arbitrary finite prefixes, exact cumulative wraps, and the quadratic product formula. |
| `SignatureLists` | 13 | The exact finite candidate-list lower bound, existential attainment, and finite-summary capacity in the stated observation model. |
| `TranslatedIsometry` | 5 | Divisibility preservation and injectivity of the translated partner map on unit inputs. |
| `DyadicOrbitIsometry` | 19 | The actual map on dyadic units, an explicit inverse, bijectivity, and congruence/signature preservation through arbitrary iteration. |
| `DyadicMatrixBridge` | 11 | Actual iterates represented by matrix powers, proved unit denominators, and exact dyadic displacement/divisibility formulas. |
| `KernelResidueCertificate` | 6 | An algebraic certificate for a whole product-residue class, including the historical finite bit statement. |
| `DyadicReturnCriterion` | 1 | An exact return criterion at every power-of-two time. |
| `DyadicReturnTimes` | 2 | The least period and every natural-number return time under exact scalar annihilation hypotheses. |

For odd natural `N`, a unit `x` in `ZMod (2^k)`, and

$$
T_N(x)=2+N/x,\qquad h_N(x)=N+1-(x-1)^2,
$$

the new bridge proves

$$
(T_N^{2^j}(x)-x)(a_j+b_j(x-1))=b_jh_N(x).
$$

The denominator is proved to be a unit, including in this ring with zero
divisors. The existing coefficient result expresses `b_j` as `2^j` times an
odd number. Cancelling these unit factors gives

$$
T_N^{2^j}(x)=x\quad\Longleftrightarrow\quad 2^j h_N(x)=0.
$$

If `2^r h_N(x)=0` and `r>0` implies `2^(r-1) h_N(x)≠0`, then

$$
\operatorname{minimalPeriod}(T_N,x)=2^r,\qquad
T_N^n(x)=x\quad\Longleftrightarrow\quad 2^r\mid n.
$$

The hypotheses describe scalar arithmetic in the modular ring; they do not
assume the claimed period. The theorems include the fixed-point case `r=0`
and the return at time `n=0`.

The affine recurrence theorem applies to a supplied row and all finite
prefixes. The signature theorem applies to finite prime-pair buckets in its
specified information model. Its attaining candidate set is existential.
Neither result supplies a uniform efficient factor selector from the full
product.

### Evidence and reproducibility

- [New-proof receipt](../../projects/reverse-multiplication-certificates/verification/receipt.json): source hashes, exact compiler and Mathlib revision, timings, and all audited declaration names.
- [Complete compiler and axiom transcript](../../projects/reverse-multiplication-certificates/verification/compiler.log).
- [Ordinary Lake build](../../projects/reverse-multiplication-certificates/verification/lake-build.log): **1,327 jobs** completed. Its five format advisories concern the unchanged imported `KnownNReversibility` source; these are separate from the zero-warning isolated compilation.
- [Lake-build receipt](../../projects/reverse-multiplication-certificates/verification/lake-build-receipt.json).
- [Verification procedure](../../projects/reverse-multiplication-certificates/verify.py): checks Lean 4.35.0 and its compiler commit, the pinned Mathlib checkout, the aggregate/audit module sets, fresh source compilation, and complete axiom-audit termination. It uses prepared dependency objects rather than independently rebuilding all of Mathlib.

The shared core also rebuilt successfully in **35 Lake jobs**. Its exhaustive
audit checked **825 theorem constants**, with no warnings and only the same
three standard axioms. These are existing constants, including private and
generated helpers; they are not 825 new mathematical results.

[Shared-core receipt](shared-receipt.json) · [Build transcript](shared-build.log)
· [Complete axiom report](shared-axioms.log)

## Directory-wide replay coverage

The fixed baseline is `5a551c3e328ff432b8ea5e566426f34a97748a98`.
It contains **444 regular Lean source files and one tracked source symlink**
under `problems/rsa/lean`. The assigned profiles cover 368 regular sources on
Lean 4.35.0, 58 on Lean 4.33.1, and 18 on Lean 4.19.0. The new proof project
and new `AuditAll.lean` are additions to that baseline.

While this replay was running, `main` advanced to
`4b41cec0c79f713f9fa1f53a5bac76427518c724`, which adds a separate bounded-recovery
development and changes the shared `RSA.lean` and `Audit.lean` entrypoints.
Those later additions are outside this fixed 444-file census. This report
does not attribute their verification to the baseline replay or count their
results among the 73 new theorems in this PR. The receipts preserve the exact
source hashes used for the shared-core checks.

<!-- FINAL_COVERAGE_START -->
**433 of 444 regular baseline source files passed**: 421 with unchanged
baseline bytes and 12 with the documented repairs. The unchanged tracked
source symlink also passed. Eleven regular baseline files remain unverified
in this replay.

| Assigned Lean profile | Unchanged files passed | Repaired files passed | Total passed / baseline | Unverified |
| --- | ---: | ---: | ---: | ---: |
| 4.19.0 | 18 | 0 | 18 / 18 | 0 |
| 4.33.1 | 54 | 0 | 54 / 58 | 4 |
| 4.35.0 | 349 | 12 | 361 / 368 | 7 |
| **Total regular files** | **421** | **12** | **433 / 444** | **11** |

The source symlink is counted separately, as is one additional compatibility
check of `GcdBlocks` on Lean 4.35.0. Neither increases the regular-file total.

[Source-by-source coverage ledger](directory-coverage.json) ·
[Portable evidence archive](directory-replay-evidence.tar.gz) ·
[Reconciliation procedure](reconcile.py) ·
[Fixed baseline inventory](baseline-source-inventory.json)

The archive contains 1,111 members, including its own manifest. Every
manifest entry records its size and SHA-256 fingerprint. Its archive SHA-256
is `9c301974533845970b2e74748152018f98fa58daa8006ec10168cad78e07bdf5`.
Coverage references identify the exact archive member containing each receipt
or log. Runtime, dependency, and generated-object binaries are excluded.

### Remaining source gaps

| Area | Regular files | Exact scope and observed reason |
| --- | ---: | --- |
| Lean 4.33.1 collections | 4 | `quadratic-products/QuadraticDivisors.lean`, `certified-trial-factor/CertifiedTrialFactor.lean`, and `factor-ratio-bounds/FactorRatioBounds.lean` hit the explicit 2,000 MB interpreter limit; `quadratic-products/RealPrimeLists.lean` was blocked by its local dependency. A proposed 2,150 MB attempt was stopped by the reserve guard before invoking Lean. |
| GCD/sunflower supplement | 4 | `Capacity.lean` timed out at 360.048 seconds. `CapacityBridge.lean`, `CapacityRanks.lean`, and `AuditSupplement.lean` remain blocked. |
| Pascal aggregate and audit | 2 | `pascal-prediction/PascalPrediction.lean` and `pascal-prediction/Audit.lean` remain unverified. All eleven repaired individual modules have current-source pass evidence. In particular, `Connections` has an earlier matching 108.757-second pass, followed by a 360.050-second timeout during the final aggregate replay. |
| Optional published sunflower import | 1 | `projects/gcd-sunflowers/supplement/published/WithFixedBase.lean` depends on the separate upstream development and was not replayed in a joint environment. |

### Completed late checks and audit scopes

The final **FactorError** run checked all **14 source modules**. Its large
ordinary-kernel finite certificate passed in **185.760 seconds**, within the
360-second budget. The aggregate and audit then passed. The audit prints
**113 distinct named declarations**, with only the three standard axioms;
this is a named audit rather than an exhaustive private/generated-constant
audit. The earlier 180-second timeout, interrupted session, and prerequisite
memory-limit failures remain in the archive.

The **grid** replay checked all **82 affected patched engine modules**, all
**seven baseline grid sources**, and **15 named axiom checks**. The engine is
pinned at `c91cc3f4947caca8977e81a5d14244f73b5ae2b1`, with exact patch SHA-256
`d9ff56c5121e1dd6040b4f2ff66c2d2b9ca8ae9a117a93a2b9fae3a3cf2b0021`.
After a namespace-layout repair, 87 compilations passed at the 2,500 MB cap.
A separate continuation validated their source, log, and object hashes,
retained their original records, and freshly compiled only `InputRate`,
`AbundanceDirection`, and the audit at 4,000 MB. Those three jobs passed in
9.17 seconds. Every module is counted once. The separate numerical
`check_counts.py` experiment was not run.

Within the **Lean 4.33.1** replay, **15 of 21 groups**, covering **43 source
files**, received complete exhaustive audits of **1,862 theorem constants**.
The other eleven compiled files belong to `general-factor-models`,
`idempotents`, and `factor-midpoint-search`; their exhaustive audits remain
resource-limited. The four uncompiled files are listed above. The modern
route checks separately cover **617 explicitly named declarations**. These
counts have different scopes and are not added into a single count of
unique mathematical results.

The older-profile source logs contain **seven actual lint diagnostics**;
the frozen raw counter records nine occurrences of `warning:` because two
are hint text. The patched-engine logs contain **499 actual warning
headers**, while the raw counter records 512 occurrences, including thirteen
hint sentences. All seven grid sources and the grid audit have zero warnings.
These legacy warning records are separate from the zero-warning isolated
compilation of the new proof bundle.
<!-- FINAL_COVERAGE_END -->

Coverage is counted by distinct baseline path, its assigned compiler profile,
and its source hash. Repeating an imported module does not increase coverage.
A compatibility check under a different profile is recorded separately.
The symlink is checked against its resolved source hash as well as its link
target. Repaired sources, including `RSA/ToothPrefix.lean` and the Pascal
import repairs, are identified separately from unchanged baseline sources.

An executor interruption discarded some earlier temporary evidence. The
current coverage accepts only fresh, durable compiler receipts and matching
logs. Recovered notes and retrospective counts do not supply proof-check
credit. An interrupted compiler session is distinguished from a recorded
timeout or a reported Lean error.

## Trust and statement boundaries

The fresh [baseline token scan](baseline-trust-scan.json) masks comments and
strings. It finds no `sorry`, `admit`, explicit `axiom`, `unsafe`,
`implemented_by`, or `bv_decide` token. It finds one `native_decide` use in
`projects/prediction-checks/ExactCountBit.lean`. This is a source inspection,
not a substitute for transitive axiom auditing.

The archival finite proof retains its native-evaluator axiom. The new
`KernelResidueCertificate` gives a separate ordinary-kernel proof and
generalizes the statement to every natural pair with
`(p*q) % 65537 = 15849`, without requiring prime factors. The historical
source remains preserved as historical evidence.

Successful compilation does not establish a proposition merely defined as
a value of type `Prop`. In particular, `RSA/Questions.lean` contains eight
open specifications, and the Matsui project encodes NP-completeness targets.
These definitions remain statements of proof obligations.

The GCD/sunflower supplement also has an explicit boundary:
`CapacityBridge.sharp_capacity` assumes `ExponentialSunflower r`.
Its optional `published/WithFixedBase.lean` imports
`OAI.Combinatorics.Sunflower.FixedBase` from external revision
`3344da59991ed94f9ba711217b29c1d760badfa6`. A successful conditional adapter
build does not discharge that external premise or check a joint build with
the optional upstream theorem.

## Repairs to the replay workflow

`replay.py` now excludes nested Lake project roots, dependency directories,
and Lake configuration sources from a parent's source list. In particular,
the Lean 4.33.1 GCD/sunflower parent and its Lean 4.35.0 supplement retain
separate import roots and compiler requirements.

The grid-cost manifest now identifies its actual Lean 4.35.0 patched-engine
replay, while preserving the earlier 4.33.1 label as historical metadata.
The dispatcher uses the project-specific script and requires the named
`RSA_GRID_COST_REPO` environment variable. Missing configuration fails
explicitly. Regression checks cover the nested-project exclusion, real
GCD parent source count, metadata, missing-variable failure, and safe
argument-array dispatch. A mocked dispatch test does not count as a grid
proof build.

The replay runner also checks the selected executable's actual Lean version
before compiling. A mismatched override or an unrecognized version banner
fails explicitly, and a successful receipt records the verified banner.
The grid dispatch performs the same check in its prepared Lake environment.
Regression checks verify that a version mismatch is rejected before any
proof-compilation call.

Three Lean 4.33.1 groups needed a separate repair to their generated audit
headers. A `module` audit root with `import all` for each local target avoids
loading unnecessary private dependency data while retaining private and
generated local theorem constants. The audit body still enumerates constants
by defining module and runs `collectAxioms` with the same rejection of
nonstandard axioms. A reference comparison reproduced all 62
`PascalCarryBridge` theorem names and their axiom sets exactly, including
private and generated helpers. The repaired audits cover
`balanced-certificates`, `gcd-sunflowers`, and `matsui-statement`.
The original replay driver remains fingerprinted and unchanged; the separate
repair driver, generated audit sources, reference validation, and all earlier
attempts are included in the evidence archive. This repair is applicable to
module-based targets, not the three remaining legacy-import audit groups.

The shared-core edit in `RSA/ToothPrefix.lean` replaces a deprecated rewrite
lemma with its current equivalent. The rebuilt shared core and exhaustive
axiom audit verify that repair.

Nine Pascal modules replace the umbrella `import Mathlib` with selective
imports; `Connections` and `Words` also name their direct dependencies
explicitly. These are eleven import-header repairs. Each repair records the
original and current source hashes and an identical hash for every byte after
the import header. Definitions, theorem statements, proof bodies, options,
and all remaining source text are unchanged. The initial Arithmetic
and Challenge attempts each reached the 180-second budget; Coding was
deliberately interrupted when the repeated-attempt controller was stopped.
A separate 60-second import-only diagnostic timed out before reaching
`#check Nat`, independently demonstrating substantial loading overhead.
The final coverage ledger records the results for the repaired source hashes
and retains the original attempts.

## Paths forward

1. Identify the scalar annihilation exponent explicitly from the truncated
   two-adic valuation of `h_N(x)`, then prove the full orbit census.
2. Establish the stronger relationship between orbit-index distance and
   state distance, with the required congruence and nonzero hypotheses.
3. Connect the mathematical recurrences and finite cost models to executable
   implementations and a concrete bit-machine cost semantics.
4. Discharge the remaining externally dependent replay obligations and
   distinguish their imported premises from local conditional adapters.
5. Prove an efficient uniform rule selecting a factor-revealing state from
   the full product. The present orbit and information-model results leave
   that selection question open.
