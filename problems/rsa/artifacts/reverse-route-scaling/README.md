# Scaling evidence and verification

By **Dom the Developer** · December 2, 2026

The [paper](../../papers/reverse-route-scaling/) and its
[claim register](../../papers/reverse-route-scaling/CLAIMS.md) explain the
mathematical scope. The final formal authority is
[lean-verification.json](lean-verification.json), produced from the exact
published sources and a clean dependency rebuild.

| Location | Contents |
|---|---|
| `lean-verification.json`, `lean-logs/` | Integrated receipt, all 196 public axiom checks, compilation logs, and normal Lake build log. |
| `paper-verification.json`, `paper-data-verification.json` | Frozen review of all 12 PDF pages, plus a separate portable check of the published tables, metadata, file hashes, and source receipts. |
| `degree/` | Proof-development explanations and component receipts for the complete degree theorem. |
| `obstruction/` | Complete four-bit 64-edge route witness, independent verification, archived solver models, human-readable route table, and 37-theorem component audit. |
| `precision/` | 31-theorem component manifest and audit extracted from the final integrated run. |
| `arithmetic/kernel_benchmark.json` | 832 supplied-operand cases through 8192-bit precision, stage checks, timing and memory measurements. |
| `arithmetic/block_lifts.json` | Complete declared small modular-extension audit, including comparison with brute force. |
| `scaling/` | Cost analysis, exact small pair counts, and rigorous explicit-table lower bounds. |

Some component receipts record development-stage paths or compiler timings.
Their source hashes identify the corresponding immutable mathematical files.
The integrated receipt supplies portable repository-relative source paths,
the final 196-theorem inventory, and the complete publication build.

The complete degree theorem and the four-bit obstruction are now Lean
theorems; earlier notes describing those links as unfinished or solver-only
are historical. The normal-form evaluator is given both a target and an odd
operand. Its benchmark does not measure factor selection from a product alone.

Reproduction commands are in the
[code README](../../code/reverse-route-scaling/README.md) and
[Lean README](../../lean/projects/reverse-route-scaling/README.md).
