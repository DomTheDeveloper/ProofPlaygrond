# RSA Lean verification

By Dom the Developer.

The [source inventory](../rsa-source-snapshot.json) records the archive at commit
`e30075d91d3fca4964ad22962b899d90fd94ccc8`. The
[conversation index](../../CONVERSATION-CLAIMS.md) gives the scope of the mathematical claims.

## Master project

Lean 4.35.0 verified all **151 modules** reachable from `Master.lean` and
audited **2,335 unique public theorem names**. The [master receipt](master-verification.json)
lists every module's source and object digests and every theorem's axiom set.
The final pass reused 137 modules from earlier passes of this audit and 12 from
independently checked compilations with matched source and dependency closures.
It compiled the all-width finite checker and the final master entry point.
The observed axioms were `propext`, `Classical.choice`, and `Quot.sound`.
All [13 supplemental audit and test entry points](supplemental-checks.json) passed.

## New and newly integrated declarations

An [integrated kernel audit](integrated-claims.json) checked 59 public theorem
declarations in the nine changed modules. It includes the complete source bodies
of the required local dependencies. Fifteen of the declarations in the
all-width checker module carry forward historical statements.

## Isolated projects

| Proof family | Checked scope |
| --- | --- |
| Recovered conversation sources | A [clean replay](../../sources/recovered/december-02/verification.json) checked the 36 recovered files and 26 dependencies. The [replay script](../../sources/recovered/december-02/verify.py) selects Lean 4.35.0 or 4.19.0 according to the source group. |
| Exhaustive relation tables | The [all-width port](finite-optimality-verification.json) retains 15 historical statements and adds 4 theorems. Its independent mathematical dependencies are the structural upper and lower bounds. The earlier eight-component run, the two direct resource limits, and the [final component replay](exhaustive-component-verification.json) are recorded separately. Lean returned all [223 requested names](exhaustive-axioms.log) through the component route. |
| Arithmetic sieves | The [original-project checks](isolated-projects-verification.json) cover the Lean 4.19 release and both forms of its extension, with 462 distinct audited theorem names. |

The source project under `problems/rsa/lean` has its own `RSA` import root.
The original `AuditAll.lean` driver passed in a source- and object-matched compilation.
An independent [equivalent driver](AuditModules.lean) confirmed the same selection of
2,093 theorem constants, including generated and private declarations.
The [receipt](equivalent-audit.json) binds the [returned names and axioms](AuditModules.log)
to this run.

The [per-path replay and historical evidence](archive-proof-coverage.json)
covers all 626 archived Lean paths.

| Evidence for a path | Paths |
| --- | ---: |
| Current direct compiler check | 98 |
| Earlier successful check with matching source | 511 |
| Checked copy with identical source, module and pins, or identical project tree | 15 |
| Validated Lake configuration written in Lean | 1 |
| Joint upstream build unverified | 1 |

The last row is `gcd-sunflowers/supplement/published/WithFixedBase.lean`.
Its local supplement compiled under Lean 4.35.0. The imported upstream theorem
uses a separate Lean 4.34.1 project. The optional adapter has no verified
joint build across those pins. A [separate Lean check](InterfaceProbe.lean)
accepted the exact upstream proposition as an argument to the local theorem.
The [interface receipt](sunflower-interface.json) identifies the upstream source
and records the scope of that check. The ledger gives the full paths and source revisions.

Run `python lean/audit/rsa-consolidation/verify_public_coverage.py . lean/audit/rsa-consolidation/archive-proof-coverage.json`
at the repository root to verify the recorded source hashes and the cited
historical receipts.

## Source checks

Run the following commands from the repository root to reproduce the SHA-256
comparison and lexical scan. The scan checks explicit tokens outside comments
and quoted strings. Compilation and axiom checks provide the proof evidence.

```sh
python lean/audit/verify_rsa_snapshot.py --compare-sources
python lean/audit/rsa-consolidation/scan_rsa_sources.py lean/archive/rsa
```

The [recorded scan](source-markers.json) covers 626 paths and 560 distinct
source texts. Every reported marker count was zero.
