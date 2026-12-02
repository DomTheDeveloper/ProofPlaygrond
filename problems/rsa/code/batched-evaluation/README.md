# Batched public evaluation

By **Dom the Developer**.

This directory preserves the frozen arithmetic sources and recorded measurements
used in [Batched Public Evaluation and the Remaining Factoring Bottlenecks](../../papers/batched-evaluation/).
The algebra kernels are bounded to moduli at most `2**40`. The geometric kernel also
bounds effective degree plus output count by 2,048.

## Reproduce the recorded arithmetic experiments

From this directory, with Python 3 and assertions enabled:

```sh
cd evaluator_batch
python batch_independent_audit.py
python geometric_audit.py
python stride_audit.py
python batch_benchmark.py
python geometric_benchmark.py
python make_figures.py
```

The first five programs use the standard library. `make_figures.py` additionally
requires Matplotlib. Commands regenerate their JSON or figure outputs; preserve
the checked-in results if the original observations are needed. The recorded
runtime was Python 3.12.16, and timings will vary across hosts.

Keep `evaluator_batch` and `evaluator_joint` as sibling directories. The latter
contains the frozen previous evaluator and the generated 20–40-bit corpus.
Known factors in that corpus are used for external validation only; each timed
recovery callable receives `N` alone.

## Scope and results

The factorial gcd identity is exact under the semiprime promise. Its polynomial
construction is classical. On the recorded 40-bit cohort it improved streamed
factorial evaluation but did not beat the previous evaluator or trial division.

The geometric primitive evaluates a supplied polynomial by one convolution. At
degree 1,024 and 1,024 points it measured 7.68 times faster than the generic
remainder tree and 17.93 times faster than independent Horner evaluations. Those
times do not include constructing a factoring collision family.

The paper's revised theory cites Harvey–Hittmeir's 2026 large-order theorem.
For the unit-stride conditional frontier, that result removes the former order
threshold restriction. Processing the full implicit coefficient family with
the claimed stronger cost remains unproved.

No new general factoring exponent or efficient RSA-size recovery is established
by these arithmetic experiments. The paper separates proved implications,
external theorems, measured behavior, and open assumptions.

## Evidence

Raw timings, operation counts, memory samples, and source SHA-256 hashes are
preserved in the JSON files. [Convenient evidence copies](../../artifacts/batched-evaluation/)
are linked from the paper. Traced memory is Python allocation memory, not process
RSS. Imports, loading, warmup, diagnostics, and external answer checks were outside
the timers. Per-input algorithmic construction was included.

## New implicit-product and coverage work

Keep `rsa_1024_validation`, `evaluator`, `evaluator_batch`, and `evaluator_joint`
as sibling directories. The first contains the new work; the other directories
preserve unchanged dependencies. From `rsa_1024_validation`:

```sh
python q_pochhammer_audit.py
python coverage_audit.py
python q_pochhammer_benchmark.py
```

The implicit geometric product begins from only `N, A, q, K`. Each timed call
builds its polynomial, evaluates its blocks, and handles the tail. At `K=2**20`
over the fixed 40-bit modulus, its three-repetition median was 10.034071 ms
versus 245.567567 ms for streaming. All 1,155 product cases passed, with 120
additional construction checks and 10 invalid-input rejections. The exact
coverage/pruning audit passed 31,845 checks. These implementations preserve
their stated small-input bounds; neither measures general RSA recovery.

## Ten generated 1024-bit products

The completed, closed experiment is in `rsa_1024_validation`. The public corpus
contains ten exact 1024-bit products, each generated from independent 512-bit
probable primes and conditioned only on product bit length. The five protocol
sources and plan were frozen before generation. Each worker received only a
public corpus index and performed the fixed N-only prefix/discriminant search.

**Result: 0 of 10 factors recovered; no timeouts.** Every case completed 18,080
prefix products and 81,920 discriminant tests. Median complete-process time was
138.20668 ms; that is time to finish an unsuccessful bounded attempt. The older
`N <= 2**40` evaluators rejected all ten inputs separately.

`private_truth.json` is the generator's original factor and probable-prime
transcript file. It was opened for verification only after all attempts ended.
It is published as audit evidence, never as a successful factor-recovery output.
The factor-aware candidate distances in `verification_and_posthoc.json` were
computed afterward and were not fed back into another attempt. The files
`corpus_binding.json`, `pre_attempt_commitment.json`, and `freeze_manifest.json`
record the data/source commitments. They establish the recorded protocol and
source dataflow, not a tamper-proof timestamp or an OS security sandbox.

The experiment deliberately refuses another attempt after truth exposure; the
included marker preserves that closed state. Do not treat a repeat with known
truth as another blind trial. To recheck the recorded products, primality
transcripts, post-hoc arithmetic, and legacy input bounds, install SymPy 1.14.0
and run `python verify_results.py`. This verification reads the known factors
and does not perform another recovery attempt. The factors remain labelled
probable primes, not certified primes.

The [experiment PDF](../../papers/batched-evaluation/validation_1024.pdf),
[implicit-product proof](../../papers/batched-evaluation/implicit_collision_compression.pdf),
and [coverage proof](../../papers/batched-evaluation/coverage_theorem.pdf) state
the measured results and the unresolved global family-compression obligation.
