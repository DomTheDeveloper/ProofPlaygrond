# RSA Lean verification

By Dom the Developer.

The [source inventory](lean-source-inventory.tsv) records every `.lean` path, Git mode and Git blob ID on proof commit `9be4ae296ef0e246ea7e2f4d1e637b8990041f53`. It includes files with the same contents at different paths. The [conversation crosswalk](../../RSA-CONVERSATION-RESULTS.md) describes the mathematical statements and their hypotheses.

| Part of the tree | Paths |
| --- | ---: |
| Reachable from `Master.lean` | 156 |
| Standalone audits and tests outside that import graph | 6 |
| Additional audit and example wrappers | 9 |
| Preserved RSA archive | 626 |
| Separately pinned projects | 67 |
| Recovered sources | 37 |
| **Total** | **901** |

The [secondary evidence table](lean-secondary-evidence.tsv) covers the 119 paths outside the master and RSA archive. It links each source to a compiler receipt, a historical audit, or a comparison with previously checked proof text.

## Master results

Pinned Lean 4.35.0 checked 156 modules, then printed the axioms of all 2,396 named public theorems. The returned names matched the expected set exactly. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. The final run recompiled the three changed modules and validated the source, object and transitive dependency hashes for the other 153. [Result](master-summary.json) · [Compiler receipt, source hashes and all 2,396 axiom reports](master-verification.tar.gz)

The preceding integration covered 155 modules and 2,375 public names. It included the five conversation modules, which also passed a separate 61-name audit. The 21 further names come from finite graph optimality and the periods of truncated Lambert coefficients. [Prior integration and object provenance](prior-master-verification.tar.gz) · [Independent five-module audit](five-module-verification.tar.gz)

## Archive identity

The archive checker matched 626 Lean paths and 98 build files in each tree. It compares SHA-256 digests over file contents, including the resolved source of the semiprime supplement symlink. The archive stores that target as a regular file. The source snapshot is `e30075d91d3fca4964ad22962b899d90fd94ccc8`. The original 483-path snapshot contained 467 same-path matches, 16 older versions, and none of the 143 newly added paths. The archive records both inventories. [Snapshot and reproduction command](../../archive/README.md)

The [per-source archive table](archive-coverage.tsv) lists all 626 paths. The [full evidence and individual receipts](archive-evidence.tar.gz) include original-compiler checks, replays on another compiler, and the package-configuration check.


The strongest available record for each of the 626 paths is listed below. The classes are disjoint.

| Record for the archived source | Paths |
| --- | ---: |
| Fresh compiler check at its original path and toolchain | 113 |
| Earlier compiler receipt matched to the source at that path | 496 |
| Byte-identical copy of a checked project | 13 |
| Same module and ten dependency pins matched to a build at a second original path | 2 |
| Pinned Lake configuration loader succeeded | 1 |
| Interface checked, joint build outstanding | 1 |

The last row is `lean/projects/gcd-sunflowers/supplement/published/WithFixedBase.lean` within the RSA archive. Lean checked that the upstream theorem's specialized statement matches the local input type. The local project pins Lean 4.35.0 and the external proof pins 4.34.1. A successful build importing both would close this last gap. The ten default GCD supplement sources compiled on their own pins, and their 19-name axiom audit passed.

The original shared RSA package also passed two audits. Lean returned all 756 named public theorems, then all 2,093 theorem constants when private and generated names were included. The full archive evidence contains both transcripts.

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
