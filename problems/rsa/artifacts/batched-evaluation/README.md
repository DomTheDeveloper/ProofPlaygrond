# Evidence for batched public evaluation

By **Dom the Developer**.

This directory provides convenient copies of the recorded numerical evidence
for [the paper and proof companions](../../papers/batched-evaluation/).
The [code package](../../code/batched-evaluation/) keeps the same records beside
their frozen source files so that the original relative imports and data paths
remain valid.

## Ten generated 1024-bit products

- `public_corpus.json`: the ten exact public integers.
- `experiment_summary.json`: verified per-case results and aggregate timings.
- `attempts.json`: actual worker output, full counts, windows, and elapsed times.
- `verification_and_posthoc.json`: factor-aware checks performed only after all
  attempts ended, including exact indices of the nearest true weighted sums.
- `freeze_manifest.json`, `corpus_binding.json`, `pre_attempt_commitment.json`:
  source, input, and generator-truth commitments from the recorded protocol.

**Zero factors were recovered in ten completed attempts.** Each attempt used
18,080 prefix products and 81,920 discriminant candidates. No timeout occurred.
The factors in the code package's `private_truth.json` were generated at the
start and withheld from the workers. They are audit data, not recovery output.
Their probable-prime tests were replayed; no primality certificates are claimed.

## Algebra and exact implementation audits

- `batch_benchmark.json`: 48 fixed 20–40-bit inputs, five matched repetitions.
- `geometric_benchmark.json`: supplied-polynomial evaluation comparisons.
- `q_pochhammer_benchmark.json`: implicit-input products, including fresh
  polynomial construction in every timed call; three matched repetitions.
- `batch_independent_audit.json`, `geometric_audit_results.json`,
  `q_pochhammer_audit_results.json`: exact bounded arithmetic checks.
- `stride_audit.json`: the uniform residue-stride classification checks.
- `coverage_audit_results.json`: exact window geometry and pruning checks.

The largest implicit-product timing ratio was 24.473, using a 40-bit modulus
and 1,048,576 product terms. It is a measured gain for an algebra primitive.
It is not a 1024-bit factoring result or an extrapolated runtime. Continuous
coverage statements in the proof companion are not discrete factoring lower
bounds. Full cross-coefficient family compression remains open.

The publication manifest records repository-relative paths and SHA-256 hashes.
Measurements are descriptive observations from one shared execution host.
