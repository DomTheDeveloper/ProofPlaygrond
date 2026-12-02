# Exact adjacent-quotient cancellation in Lean

By **Dom the Developer**.

`AdjacentCancellation.lean` contains **16 new theorem declarations**, freshly
compiled using Lean 4.19.0 with warnings treated as errors. It imports the
unchanged `QuotientBlocks.lean` dependency, whose **16 existing declarations**
are compiled and audited separately. That dependency imports only `Std`.

## Mathematical statements

For every positive natural number `n` and natural denominator `k`, the module
proves

```text
n / k = (n - 1) / k + (if k divides n then 1 else 0).
```

This includes Lean's convention that natural-number division by zero is zero.
For ordinary mathematical division, restrict the statement to `k > 0`.

For an arbitrary nonnegative increment sequence `f` and a function `S` with
`S(q) = S(q-1) + f(q)` at every positive `q`, it proves the additive identity

```text
S(n / k) = S((n - 1) / k) + (if k divides n then f(n / k) else 0).
```

An additive equality avoids assuming that truncated natural subtraction can
be freely rearranged. No condition on `S(0)` is needed: a constant offset
cancels.

For a legal starting index `left`, set `q = n / left` and `right = n / q`.
Throughout that right-maximal constant-quotient block, the module proves

```text
k divides n  iff  k = right and q * right = n.
```

Thus the complete divisor-weighted sum over the block is exactly
`if q * right = n then f(q) else 0`. The generic statement permits zero
weights and does not specialize `f` to Euler's totient.

## Actual executable routine

The public `endpoint n f left` routine first obtains the complete ordered
block list from the existing certified quotient grouper. Its `endpointFold`
then tests the endpoint guard once for each supplied block and evaluates
`f(q)` only for a surviving endpoint.

The new proof establishes that its returned value equals the complete direct
sum of `if k divides n then f(n/k) else 0` over the interval. It also proves
that this value equals the difference between the two corresponding prefix
sums evaluated at `n/k` and `(n-1)/k`. The supplied interval may be empty;
the `left=2` specialization includes `n=0` and `n=1` for the direct sum.
The adjacent-prefix theorem itself assumes `n>0`.

Exact source-level counters for the second-pass fold satisfy:

- `guardTests = blocks.length`.
- `functionEvals =` the number of blocks whose endpoint guard succeeds.
- `calls = blocks.length + 1`.

These counters exclude the preceding construction of the block list,
quotient divisions, interpreter allocations, arithmetic bit costs, and
verification/trace work. The executable certificate materializes its block
list; the separate Python implementation fuses traversal and endpoint
testing. This package does not prove those two implementations equivalent
end to end.

## Retained verification

Run from this directory:

```bash
python3 verify_adjacent.py --lean /absolute/path/to/lean-4.19.0/bin/lean
```

The compiler path is the only configurable input. The verifier freshly
compiles the dependency and new proof into an isolated temporary import
directory, then elaborates and executes `AdjacentProbe.lean`. No checked-in
`.olean` is required.

The fixture uses three nonnegative functions: constant one, identity, and
`(q*q+3*q+1) % 17`, with their exact finite prefix sums. It checks every
`n=0..64` and every positive initial index through `n+2`. Independent Python
references construct every quotient individually and discover runs by
adjacent comparison, without using `right=n//q` to discover endpoints.

| Retained check | Count |
|---|---:|
| Complete sum cases | 6,630 |
| Emitted block records | 17,502 |
| Adjacent-floor cases | 2,272 |
| Included zero-denominator floor cases | 64 |
| Correlated result-scalar comparisons | 235,178 |

The arithmetic fixture uses `n=1..64` and `k=0..n+2`. The sum cases, block
rows, functions, and arithmetic checks reuse inputs; they are not independent
experimental trials. Input coordinates and block sequence indices are
excluded from the comparison total.

Actual counters over all sum cases are **17,502 guard tests**, **10,209
supplied-function evaluations**, and **24,132 fold calls**. Their intervals
account for **137,280 original terms**; those terms were not all evaluated by
the endpoint fold. The separate exhaustive reference does evaluate the
individual terms.

The fresh retained correctness run took **5.690829104 seconds** before final
receipt assembly. It includes source checks, version query, dependency and
proof compilation, probe execution, parsing, reference construction,
comparison, and audit/value/theorem writes. Nested stage durations are not
additive totals. This is a correctness run, not a speed benchmark.

## Axiom audit and exact boundary

Every new declaration has an explicit `#print axioms` audit. Dependencies
are limited to standard `propext`, `Quot.sound`, and `Classical.choice`.
The adjacent-floor and prefix-difference chain inherits `Classical.choice`
through `Std`'s `Nat.succ_div`. The endpoint localization, endpoint execution,
and counter proofs do not require it. No custom axiom or proof placeholder
is declared.

The certificate does **not** formalize the divisor-sum identity for Euler's
totient, a complete totient recursion, memoization or cache representation,
the separate Python fused implementation, or asymptotic arithmetic/bit/
storage bounds. These boundaries are repeated in the machine-readable
receipt. No cryptographic-size evaluation or factor-recovery routine is
part of this fixture.

## Evidence files

- `AdjacentCancellation.lean`: proved definitions and statements.
- `QuotientBlocks.lean`: byte-identical prior dependency, verified by SHA-256.
- `AdjacentProbe.lean`: actual fixed executable comparisons.
- `verify_adjacent.py`: fresh compiler/audit/execution/reference verifier.
- `adjacent-verification.json`: scope, counters, timings, and source hashes.
- `adjacent-values.json`: all actual Lean result rows and their field schema.
- `AdjacentCancellation-audit.txt` and `QuotientBlocks-audit.txt`: compiler
  axiom-audit output.
- `adjacent-theorems.tsv`: new theorem inventory and dependencies.
- `retained-run.log`: compact retained verifier result.

Rerunning the verifier changes timing and timestamp fields. The observations
above refer to the retained files.
