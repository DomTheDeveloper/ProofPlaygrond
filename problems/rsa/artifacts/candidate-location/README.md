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
