# RSA Lean verification

By Dom the Developer.

The [source inventory](../rsa-source-snapshot.json) records the archive at commit
`e30075d91d3fca4964ad22962b899d90fd94ccc8`. The
[conversation index](../../CONVERSATION-CLAIMS.md) gives the scope of the mathematical claims.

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
Its historical `AuditAll.lean` driver timed out in the direct replay.
An [equivalent driver](AuditModules.lean) checked the same selection of
2,093 theorem constants, including generated and private declarations.
The [receipt](equivalent-audit.json) binds the [returned names and axioms](AuditModules.log)
to this run.

The [per-path replay and historical evidence](archive-proof-coverage.json)
covers all 626 archived Lean paths. Each row identifies its verification route.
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
