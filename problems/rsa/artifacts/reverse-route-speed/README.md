# Faster Bounded Factor Recovery: Evidence

By **Dom the Developer**. December 2, 2026.

This package records complete `N`-only recovery of **4,417 distinct synthetic
products**, with a largest actual input of
`4,134,093,077 = 64,817 * 63,781` (32 product bits). The
[implementation and result summary](../../code/reverse-route-speed/README.md)
distinguishes the faster affine graph traversal from the separate classical
Fermat wheel. No polynomial factoring or 4096-bit recovery is claimed.

## Authoritative matched experiment

| File | Purpose |
|---|---|
| [dataset.json](benchmark/dataset.json) | Fixed, distinct input integers and partition labels |
| [expected.json](benchmark/expected.json) | Separate generating factors for independent validation |
| [dataset-verification.json](benchmark/dataset-verification.json) | Independent sieve/product/partition verification; no solver calls |
| [dataset-package-manifest.json](benchmark/dataset-package-manifest.json) | Frozen generator, verifier, protocol, and port hashes |
| [recovery-benchmark.json](benchmark/recovery-benchmark.json) | Final source hashes, groups, work counts, startup and memory scopes |
| [recovery-benchmark-raw.jsonl.gz](benchmark/recovery-benchmark-raw.jsonl.gz) | Every measured duration, returned answer, and per-case diagnostic |
| [RUN_ADDENDUM.md](benchmark/RUN_ADDENDUM.md) | Actual run schedule and explicit prospective-protocol departures |

The 4,417 validated products comprise 4,042 complete small controls, 75
training cases, and 300 held-out cases. Only the 4,342 controls and held-out
cases enter the final timings: seven methods, seven repetitions, **212,758
complete calls**. All measured returns are correct. Every solver receives
only `N`; expected factors are checked outside timing and never initialize
or direct a search. All raw durations, including scheduling outliers, remain
in the compressed record. Warm timings include per-input setup and exact
return verification, but exclude the outer independent comparison.

The previous 20-bit box implementation is retained byte-for-byte under
`code/reverse-route-speed/original`. The separately hashed comparison module
raises its input guard to 32 bits and supplies both instrumented and
counter-free versions. The final report uses the latter for its primary
graph speed comparison.

The fixed Fermat table contains only modular residue information. Its
16,384-byte payload, 24,744-byte measured Python representation, arithmetic
generation time, and import decoding cost are separately reported. The
parity control shares an imported bounds helper, which loads the unused
wheel table; this affects cold import scope but not its parity-only loop.

## Written proofs and implementation audits

| File | Scope |
|---|---|
| [AFFINE_COMPLETENESS.md](affine/AFFINE_COMPLETENESS.md) | True-pair coverage and finite direct row traversal |
| [affine-speed-audit.json](affine/affine-speed-audit.json) | Independent control/extra-integer/invalid-input audit; preliminary timings |
| [fermat/COMPLETENESS.md](fermat/COMPLETENESS.md) | Midpoint bounds, residue skipping, termination, and written cost argument |
| [FACTOR_PAIR_REVIEW.md](fermat/FACTOR_PAIR_REVIEW.md) | Independent review of actual Python kernel and all table entries |
| [factor-pair-independent-audit.json](fermat/factor-pair-independent-audit.json) | Exhaustive odd-input audit below 14 bits and checked diagnostic counts |
| [COST_AND_SCOPE.md](formal/COST_AND_SCOPE.md) | Graph bounds, optional additive recurrence, and proof boundaries |
| [lean-verification.json](formal/lean-verification.json) | Clean compilation, 21 theorem axiom audits, and ordinary Lake build |
| [selection.json](tuning/selection.json) | Training-only wheel selection and frozen selected-source hash |
| [fermat-tuning.json](tuning/fermat-tuning.json) | All training measurements used to select the wheel |

The preliminary affine audit is preserved as provenance, not used in place
of the final seven-method matched experiment. Original component files and
receipts are retained beside their portable counterparts; `provenance.json`,
`port-provenance.json`, and `independent-audit-provenance.json` describe the
respective path-only integrations. The frozen tuning source snapshots are
also retained, with reproduction guidance in the
[tuning README](tuning/README.md).

The [Lean project](../../lean/projects/reverse-route-speed/README.md) proves
arithmetic certificates and local scan invariants. The Python loops,
runtime, square-root library, and table bytes are not formally verified.
The optional additive affine recurrence is proved but is not the selected
measured kernel. The present kernels remain exponential searches.

## Paths forward

Use a newly frozen synthetic corpus to assess further changes. Preserve
correctness failures and runtime tails, count the whole search, and report
the largest recovered input separately from interface limits or local
arithmetic widths.
