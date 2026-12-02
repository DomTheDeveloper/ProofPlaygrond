# Lean directory audit and proof extension

By **Dom the Developer** · December 2, 2026

Baseline: `DomTheDeveloper/math` at
`5a551c3e328ff432b8ea5e566426f34a97748a98`.
The source inventory reads immutable Git blobs. Concurrent working-tree edits
and untracked work are excluded from baseline counts.

## What was established

| Scope | Result and evidence |
| --- | --- |
| Entire baseline `problems/rsa/lean` directory | All **445 tracked Lean paths** inventoried: **444 regular source files** scanned and one symbolic link recorded separately. **4,248 theorem/lemma declarations**, of which 3,170 are public. These include historical duplicates. [Inventory](source-inventory.json). |
| Shared library | Fresh pinned-source build passed with one deprecation warning. Replacing `if_neg` by `ite_eq_right` preserved the statement and made `lake --wfail build RSA` pass. The complete module-based audit checked **825 theorem constants**, including all 228 public source declarations and their helpers. [Receipt](core-verification.json). |
| Five existing reverse-route projects | All five targeted Lake gates and **617/617 public theorem dependency reports** passed without warnings. Exact set comparison found no audit omissions or extras. Some valid local build records were reused. [Receipt](reverse-route-verification.json), [coverage](reverse-route-public-coverage.json). |
| Separate empty-output reverse-route replay | **13 modules** freshly compiled and the atlas's 132 public audits passed. `TopSentinel` received SIGKILL on two attempts; no third retry was made. This replay is **incomplete**, despite the successful ordinary project gate. [Receipt](clean-replay/receipt.json). |
| Additional historical sources | **14 files** freshly compiled; **3** reached explicit timeouts without Lean diagnostics. An import-only Mathlib check also timed out. No theorem failure can be inferred from those timeouts. [Summary](historical-replay/summary.json), [full receipt](historical-replay/receipt.json). |
| Historical finite certificate | Replaced the sole baseline `native_decide` with ordinary `decide`, preserving every other source byte and the public theorem statement. The private certificate has no axioms; the public theorem uses `propext` and `Quot.sound`. [Receipt](historical-kernel-audit.json), [output](historical-kernel-axioms.log). |
| New mathematical extension | **60 public theorems** for carry certificates, gcd compression, exact Euclidean counting and an aligned large-precision stage bound. [Proof guide](../../projects/reverse-carry-certificates/README.md), [integrated receipt](../../projects/reverse-carry-certificates/verification.json). |

The baseline scan found no executable `sorry`, `admit`, custom `axiom`,
`unsafe`, `Lean.trustCompiler`, `Lean.ofReduce`, `Lean.ofReduceBool`, or
`bv_decide`. Its one `native_decide` was the historical certificate repaired
in this change. Lexical scanning is supplementary evidence; compilation and
dependency auditing have their separately stated scopes above.

The final [working-tree scan](current-source-scan.json) checks all **454 regular
Lean source files**, including the ten additions, and finds none of the listed
constructs. The remaining tracked path,
`projects/gcd-sunflowers/supplement/Semiprimes.lean`, is a pre-existing symbolic
link to `../../../../../seven-semiprimes/lean/Semiprimes.lean`. Its target exists
in the pinned repository at `problems/seven-semiprimes/lean/Semiprimes.lean`
(Git blob `923bd144e1c484a40c274fb061a545f9e9ad3d23`), outside the audited subtree
and this sparse checkout. No source or proof coverage is claimed for that target.

## The two existing proof-quality repairs

`projects/prediction-checks/ExactCountBit.lean` now uses kernel reduction for
the same finite modular exclusion. The plain pinned-compiler command passed
without additional Lean flags. The final public statement is unchanged:

```lean
theorem exactBitOfAnyFactorPair (p q : Nat) (h : p*q = exampleN) :
    (((p+1)*(q+1)) % 65537) / 65536 = 0
```

Historical receipts and archive hashes are not rewritten. They describe the
earlier source; the new evidence records both old and repaired SHA-256 values.

The old shared-library audit lists omitted **18 public theorem reports**:
two congruence-of-squares theorems, five coverage-core theorems and eleven
subgroup-sum theorems. [AuditAll.lean](../../AuditAll.lean) selects theorem
constants by defining module, which also includes declarations outside the
`RSA` namespace. An unexpected axiom makes the audit fail.

## The mathematical gap closed by the extension

At baseline, `AffineCount.floorSum` was a finite-list specification. Its count
identities did not establish correctness of a Euclidean implementation.
The extension proves signed normalization and reduced transposition, defines
a terminating Lean evaluator, and proves equality to that exact existing
specification. It then derives the existing modular rectangle count from two
evaluator values.

The stage counter follows the evaluator's actual modulus branches. Paired
value/count identities make the alignment explicit. Its universal bound is
`floorSumStages M a ≤ 2*k+1` whenever `M ≤ 2^k`. The 8192-bit specialization
is **at most 16,385 positive-modulus recursive calls per floor-sum evaluation**.
This counts control stages, not bit operations inside arithmetic primitives.

The exact carry/square equivalences retain the integral-coordinate checks.
The gcd rectangle bound applies to a supplied cell and a list of distinct
witnessed carries. It does not assert a bound on the number of cells needed
by a global factor selector.

## Why this is not a claim that every file was freshly rebuilt

The pinned sources use three compiler profiles:

| Compiler | Tracked Lean paths |
| --- | ---: |
| Lean 4.35.0 | 362 |
| Lean 4.33.1 | 65 |
| Lean 4.19.0 | 18 |

There is no single flat build that correctly combines all historical import
roots. Some collections intentionally reuse module names from earlier stages.
The exact 4.33.1 compiler and matching historical dependency environment were
unavailable in this run. A 4.19.0 executable exists, but a matching prepared
Mathlib environment was not found. These files were not silently compiled with
4.35.0 or labeled verified from a source scan.

The selected 4.35 historical replay records 264 pinned source files: 14
successes, three timeouts, one excluded historical native certificate, and 246
not checked after the import/runtime blocker. All eight prepared dependency
package revisions matched their declared pins. The existing upstream engine
cache also matched its exact required revision; it was not rebuilt or executed.

The three timeout sources were `Budget.Mixed`, `Budget.Boundary` and
`nested-restoration/Examples.lean`. The last file has demonstrations and
`#eval` commands, not theorem declarations; its eleven-file universal proof
closure compiled successfully.

The separate `TopSentinel` replay was killed without a Lean diagnostic. On
the bounded retry, peak child RSS was approximately 1.01 GiB. Available host
memory was low, but kill counters were unavailable, so the precise cause of
SIGKILL is not established. The identical source passed the earlier ordinary
Lake gate and complete public dependency audit.

## Remaining integration and research obligations

- `interval-residues/Budget/Search.lean` lies outside its default aggregate;
  its explicit targeted check passed, including its three dependency reports.
- `gcd-sunflowers/supplement/published/WithFixedBase.lean` imports an undeclared
  external `OAI.Combinatorics.Sunflower.FixedBase` package. Its upstream and
  supplement use different Lean versions. The existing README explicitly
  records that the joint build remains unperformed.
- `RSA.Questions.lean` contains eight parameterized propositions. Defining a
  proposition is neither assuming nor proving it. Their generalizations are
  not gaps that can be filled by replacing a missing proof term.
- The sharp sunflower transfer statements retain their classical extremal
  hypotheses. `CarryRecurrence.leaf_bound` bounds leaves; arbitrarily many
  forced nodes require a separate work bound. The Newton work theorem retains
  its stated multiplication-cost growth hypothesis.
- A useful factor-cell selector with a uniform global cost bound remains
  unproved. The new local certificates and modular-count evaluator do not
  establish arbitrary 8192-bit factor recovery.

## Reproduce the source inventory

From `problems/rsa/lean`:

```sh
python3 inventory.py \
  --ref 5a551c3e328ff432b8ea5e566426f34a97748a98 \
  --output receipts/lean-directory-audit-20261202/source-inventory.json
lake --wfail build RSA
lake env lean AuditAll.lean
```

Each standalone reverse-route project retains its pinned toolchain, aggregate
target and `Audit.lean`. The new project's verifier checks source integrity,
complete public theorem coverage and all selected theorem dependencies. It
rejects mathematical modules omitted from its registration and preserves
partial logs if a compiler process times out.
