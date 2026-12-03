# RSA Lean verification

By Dom the Developer.

The [source inventory](lean-source-inventory.tsv) records every `.lean` path, Git mode and Git blob ID on proof commit `92c3a70fcdeef05657320c761e9736635ca27fac`. It includes files with the same contents at different paths. The [conversation crosswalk](../../RSA-CONVERSATION-RESULTS.md) describes the mathematical statements and their hypotheses.

| Part of the tree | Paths |
| --- | ---: |
| Reachable from `Master.lean` | 155 |
| Standalone audits and tests outside that import graph | 6 |
| Historical audit and example wrappers | 7 |
| Preserved RSA archive | 626 |
| Separately pinned projects | 67 |
| Recovered sources | 37 |
| **Total** | **898** |

The [secondary evidence table](lean-secondary-evidence.tsv) covers the 117 paths outside the master and RSA archive. It links each source to a compiler receipt, a historical audit, or a comparison with previously checked proof text.

## Archive identity

The archive checker matched 626 Lean paths and 98 build files in each tree. It compares SHA-256 digests over file contents, including the resolved source of the semiprime supplement symlink. The archive stores that target as a regular file. The source snapshot is `e30075d91d3fca4964ad22962b899d90fd94ccc8`. The original 483-path snapshot contained 467 same-path matches, 16 older versions, and none of the 143 newly added paths. The archive records both inventories. [Snapshot and reproduction command](../../archive/README.md)

The [per-source archive table](archive-coverage.tsv) lists all 626 paths. The [full evidence and individual receipts](archive-evidence.tar.gz) include original-compiler checks, replays on another compiler, and the package-configuration check.

## Reading the checks

A successful master audit connects the source, compiler, pinned packages, imported objects and the axiom report for each named public theorem. Separate historical projects have their own import roots. A record that only matches a source hash establishes the identity of the source seen by the earlier build. A compatibility replay under a different compiler has that compiler's scope.

The [graph audit receipt](graph-audit.json) and [transcript](graph-audit.log) cover 184 printed theorem declarations in the standalone graph audit. The [archive source scan](archive-static-scan.json) covers 5,290 named theorem and lemma occurrences across the 626 paths, including duplicates. The scanner removes nested comments and strings before looking for placeholders and trust shortcuts. Compiler outcomes and open propositions are tracked separately.

## Reproduce

From a checkout with the pinned Lean 4.35.0 and mathlib packages prepared, run these commands in the repository root.

```sh
python lean/audit/verify_rsa_snapshot.py --compare-sources
cd lean
lake env python3 check_master.py --target Master --output /tmp/rsa-master-check
```
