# Candidate-location correctness evidence

[Paper](../../papers/candidate-location/) ·
[C/GMP implementation](../../code/candidate-location/) ·
[Command reference](../../code/candidate-location/README.md)

These records concern exact arithmetic and finite correctness. Performance
benchmarking is deferred.

| Record | Contents |
| --- | --- |
| [verification.json](verification.json) | Final strict build; 445,499 core assertions; exact-image, AP-envelope, complete-window, and Hilo checks; maximum-modulus and large-integer boundaries; final C source SHA-256 fingerprints. |
| [independent-audit.json](independent-audit.json) | 15,120 interrupted window queries and 20,160 interrupted Hilo queries; independent brute oracles; sanitizer audit and its host limitation; counter-safety finding and resolution. |
| [examples.json](examples.json) | Exact partial/full-lift comparison and fixed-row endpoint checks for the repository's 928-bit RSA-280 and 2,048-bit RSA-2048 inputs. |

The core finite categories are 4,000 first-lift images, 3,872 independently
enumerated source AP envelopes, 1,980 complete interval comparisons, and
1,387 small distinct-odd-semiprime cuts. These categories overlap the main
assertion count; they should not be summed as independent experiments.

The reverse-budget suite checks eight exact windows, seven invalid input
domains, a budget exceeding 64 bits, and decimal parsing. In particular,
it verifies strict square-discriminant boundaries and nonempty zero-target
regions.

## Reproduce

From the repository root:

~~~sh
make -C problems/rsa/code/candidate-location clean
make -C problems/rsa/code/candidate-location \
  CFLAGS='-O2 -std=c11 -Wall -Wextra -Wpedantic -Werror' all check
~~~

Every retained check program is C. The small-case oracles have access to
known factors solely to validate the public-input routines.
The interval routine itself receives no factor labels.

The final strict gate reran the retained independent harness after the
counter-cap fix. The separate sanitizer audit records its earlier source
state honestly; the final strict-build fingerprints are in
`verification.json`.

For each public-size example, run the exact command listed in
`examples.json`. If the returned interval is \([L,U]\) and threshold is
\(T\), verify that \(bx^2-Tx+aN\) is negative at \(L,U\) and nonnegative
at \(L-1,U+1\), together with the reported AP endpoint congruences.
Those checks establish endpoint arithmetic, not productive-window location.
No candidate decoding or unknown-factor recovery was performed in those
two public-size checks.

## What these records establish

They support the executable contracts: exact local plans, complete
exclusion only after full coverage, verified factor pairs, and no Hilo
direction on interrupted work. The paper's universal mathematical
statements are supported by written proofs.

The examples demonstrate exact local reductions. They do not establish
runtime improvement, global inexpensive coverage, a new factoring exponent,
or an RSA-challenge factorization.

## The empirical locator leaderboard

[locator-leaderboard.json](locator-leaderboard.json) records a separate,
empirical study of the candidate-location *bottleneck* itself — how well any
cheap N-only ordering localizes the true factor half-sum, across fresh random
semiprimes of increasing size with explicit budgets. It is produced by
[`locator_benchmark.py`](../../code/atlas-maps/locator_benchmark.py) and written
up in [STRATEGIES.md §12](../../code/atlas-maps/STRATEGIES.md).

The board separates two costs that are usually conflated: **scan** (candidate
positions a locator must visit to reach the true half-sum) and **tests** (the
expensive square-tests among them). On balanced inputs the scan slope is
`~1/2` for every N-only predictor. A steppable congruence (the forced residue
class) cuts the scan by a constant factor (~4×); the necessary square sieve is
not steppable from `N`, so it cuts only the tests (~140×) and leaves the scan
slope at `1/2`. The forced sum-modulus stays `O(1)` bits (≈3.3) from 24 to 96
bit `N`, which is why no cheap ordering lowers the slope. Close factors recover
at scan ≈ 1; unbalanced half-sums are unreachable from the `√N` anchor at any
affordable budget (route them to small-factor search).

This measures the wall the exact local tools above run into; it is not a timing
comparison of the C implementation and claims no factoring advance. Run
`python locator_benchmark.py` to reproduce it (its own self-test runs first).
