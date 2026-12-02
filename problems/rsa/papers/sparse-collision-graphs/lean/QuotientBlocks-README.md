# Certified quotient-grouped finite sums

**Dom the Developer**

This independent Lean 4.19.0 module certifies an actual executable quotient-block grouper. It imports only `Std` and does not alter or depend on the separately frozen sparse-prefix proof files.

## Exact mathematical and executable scope

For every `f : Nat → Nat`, every natural `n`, and every positive initial index `left`, the executable routine `grouped n f left` computes

\[
\sum_{k=\mathrm{left}}^{n} f\!\left(\left\lfloor\frac nk\right\rfloor\right).
\]

An empty interval has value zero. In particular, `grouped_from_two` proves the requested identity for the sum over `k = 2, …, n`, including `n = 0` and `n = 1`.

At an active index `l`, the implementation computes

\[
q=\left\lfloor n/l\right\rfloor,
\qquad r=\left\lfloor n/q\right\rfloor,
\]

adds `(r - l + 1) * f(q)`, emits the block record `(l,r,q)`, and recurses at `r + 1`. The proof establishes all of the following:

1. If `1 ≤ l ≤ n`, then `q > 0` and `l ≤ r ≤ n`.
2. Every index `k` satisfying `l ≤ k ≤ r` has `n / k = q`.
3. The next quotient `n / (r + 1)` is strictly smaller than `q`, including when `r + 1` is past the end of the interval.
4. Every emitted record carries its actual bounds and floor-division labels.
5. Expanding the returned block records gives **exactly the original ordered list of indices**. This establishes no omissions, overlaps, or reordering.
6. The grouped weighted value equals the independent direct sum over that list.

The implementation uses structural fuel initialized to `n + 1 - left`. This guarantees termination, and `groupedAux_spec` proves that this initialization is sufficient to cover the whole interval. Each active block advances at least one index. The routine returns immediately when the interval ends; unused fuel is not consumed by additional iterations.

The routine also returns explicit source-level counters:

| Counter | Certified value |
|---|---:|
| `coveredTerms` | `n + 1 - left` |
| `functionEvals` | Number of emitted blocks |
| `calls` | Number of emitted blocks plus one |

`coveredTerms` is the cardinality of the original interval. It is not a claim that those terms were evaluated one at a time by the grouper. The function-evaluation counter records one application of the supplied `f` per active block.

## Quotient identities and mathematical index safety

The module also certifies the floor-nesting identity

\[
\left\lfloor
\frac{\lfloor n/i\rfloor}{j}
\right\rfloor
=\left\lfloor\frac{n}{ij}\right\rfloor.
\]

The Lean statement is total over natural numbers, using Lean's convention that natural division by zero returns zero. The usual positive-denominator identity is included.

For a **positive quotient** `q = n / i`, it proves

\[
\left\lfloor\frac{n}{\lfloor n/q\rfloor}\right\rfloor=q.
\]

Consequently, distinct positive quotients cannot map to the same index under `q ↦ n / q`. The theorem `quotient_index_injective` proves that implication explicitly. This certifies a mathematical indexing property; it does not certify array allocation, a small/large cache layout, lookup code, or the separate Python implementation.

There are **16 theorem declarations**, including the arithmetic, finite-sum, and partition lemmas supporting the main statements. Every declaration is audited exactly once. Their dependencies are limited to the standard `propext` and `Quot.sound`; there are no admissions, custom axioms, `native_decide` steps, or `Classical.choice` dependencies.

## Fixed executable verification

From this directory:

```bash
python3 verify_quotient.py --lean /absolute/path/to/lean
```

The only configurable argument is the Lean executable. The verifier compiles into a fresh isolated import directory, runs the fixed Lean probe with warnings treated as errors, checks the complete output, and writes separate quotient receipts and values.

The fixture uses every `n = 0, …, 64` and every positive `left = 1, …, n + 2`. For each interval it checks three supplied functions:

- `f(q) = 1`;
- `f(q) = q`;
- `f(q) = (q*q + 3*q + 1) mod 17`.

The independent Python reference enumerates the original indices and discovers constant runs by comparing adjacent quotient values. It does **not** use the endpoint formula `right = n // q` to construct its reference blocks. The entire emitted block trace, including each weighted contribution, is checked against those independently discovered runs. Their complete ordered interval expansions are also checked.

Separate arithmetic rows cover every legal positive start through 64, including the right endpoint, constant quotient across the entire block, strict next-quotient drop, self-duality, and absence of aliases in the mathematical quotient-index mapping. Nesting rows cover `i,j = 0, …, 8` under the stated Lean convention.

The retained fresh run passed all checks:

| Recorded coverage | Count |
|---|---:|
| Distinct values of `n` | 65 |
| Distinct `(n,left)` intervals | 2,210 |
| Grouped-sum cases across three functions | 6,630 |
| Full emitted block records | 17,502 |
| Legal-start arithmetic cases | 2,080 |
| Floor-nesting cases | 5,265 |
| Nesting cases with both divisors positive | 4,160 |
| Nesting cases involving a zero divisor | 1,105 |
| Distinct positive quotient/index pairs across the fixture | 603 |
| Checked result scalars | 143,978 |

The result-scalar count comprises eight fields per grouped-sum case, four per block record, five per arithmetic row, and two per nesting row. Input coordinates, block sequence indices, and additional inequality assertions are excluded. These are correlated verification outputs, not 143,978 independent trials. Arithmetic rows revisit inputs appearing in grouped-sum cases.

Actual instrumented totals across the 6,630 grouped runs:

| Counter | Total |
|---|---:|
| Supplied-function evaluations | 17,502 |
| Recursive grouper calls | 24,132 |
| Original interval terms accounted for | 137,280 |

The recorded run took **6.195228092 seconds** before receipt assembly. This includes frozen-file checks, version verification, fresh compilation, probe elaboration and execution, output parsing, independent references, comparisons, output-file writes, and final hash checks. It excludes receipt assembly, serialization, and writing. Substage durations are nested within this total. This is one correctness run, not a speed benchmark.

## Boundaries

The module proves a generic finite-sum transformation. It does **not** assume or prove a totient identity, establish the complete scalar totient recurrence, or formalize Python cache behavior. It also does not prove an asymptotic block-count bound, runtime bound, arithmetic bit-complexity bound, or memory bound.

The supplied function can itself be expensive. Counting its applications does not make its execution, natural division, multiplication, allocation, instrumentation, or validation constant-time. The probe's direct sums and block-output computations lie outside the grouper's counters. No factor recovery or cryptographic-size evaluation is performed.

## Files and preservation

- `QuotientBlocks.lean`: actual executable grouper, 16 audited theorem declarations, and axiom-print commands.
- `QuotientProbe.lean`: fixed bounded execution and full block traces.
- `verify_quotient.py`: fresh compilation, exhaustive fixed comparisons, integrity checks, and receipt generation.
- `quotient-verification.json`: passing receipt, exact coverage, counters, timings, hashes, and scope.
- `quotient-values.json`: complete actual Lean output and field descriptions.
- `QuotientBlocks-audit.txt`: fresh compiler output auditing every theorem.
- `quotient-theorems.tsv`: theorem names and axiom dependencies.

The prior sparse-prefix proof, probe, verifier, README, values, theorem table, audit, and receipt were checked unchanged. Their source and value hashes still agree with the original sparse receipt. The quotient receipt records their preservation hashes separately. The existing `lean-toolchain` pin remains Lean 4.19.0.

Local `.olean` files are build products and should be omitted from publication archives. The verifier generates its own fresh import file and can be used with this quotient package independently of the sparse package.
