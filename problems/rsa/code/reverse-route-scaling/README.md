# Reproducing the scaling results

By **Dom the Developer** · December 2, 2026

The Python scripts separate bounded route/extension checks from ordinary
modular arithmetic evaluation. All commands below run from the repository
root. Python 3.12 was used for the archived run. The bounded verification and
arithmetic scripts use only the standard library. The paper check also uses
Poppler's `pdfinfo` and `pdftotext`; regenerating the bounded SAT model
additionally requires the version in `requirements.txt`.

## Supplied-operand arithmetic through 8192 bits

```sh
python3 problems/rsa/code/reverse-route-scaling/kernel_benchmark.py
```

The inputs are an odd target and an independently supplied odd operand.
`inverse_doubling` evaluates an inverse by precision doubling;
`evaluate_partner` multiplies that inverse by the target. The script checks
832 deterministic cases at precisions 2, 4, ..., 8192, comparing the inverse
with Python's independent built-in inverse, checking every doubling stage,
and checking the partner product and involution. Timing, input generation,
verification, and traced evaluation allocation are recorded separately in
[kernel_benchmark.json](../../artifacts/reverse-route-scaling/arithmetic/kernel_benchmark.json).

The script does not take a product alone and choose its factors. Its timings
are measurements of arithmetic on supplied operands, not factor recovery.
Repeated timings will vary by machine and load. `--output PATH` allows a
new run without replacing the archived result; `--samples` accepts 1 through
256 samples per precision.

## Complete bounded modular-extension audit

```sh
python3 problems/rsa/code/reverse-route-scaling/audit_block_lifts.py
```

This enumerates all declared small prefix/block cases, compares the explicit
partner formula with brute-force compatible block pairs, and verifies the
affine doubling formula. The archived
[receipt](../../artifacts/reverse-route-scaling/arithmetic/block_lifts.json)
records 5270 prefix cases, 795770 tested block pairs, and 57970 compatible
lifts. Completeness for arbitrary widths is a separate Lean theorem.

## Explicit-table bounds

```sh
python3 problems/rsa/code/reverse-route-scaling/scaling_bounds.py
```

Small exact prime counts use a bounded sieve. Large-width lower bounds use
the published Rosser–Schoenfeld inequality and exact integer arithmetic;
there is no large-width prime enumeration. The conclusion applies to
separately represented active roots under the factor-field promise. It is
not a lower bound on all implicit graph descriptions.

## Four-bit route certificate

```sh
python3 problems/rsa/code/reverse-route-scaling/obstruction/verify_obstruction.py
```

This independently checks the frozen 15-route witness, one-bit edges,
disjointness, terminal ownership, the obstruction, the exact 64-edge total,
and factor decoding. It does not import Z3.

To reproduce the bounded search and regenerate its Lean certificate:

```sh
python3 -m pip install -r problems/rsa/code/reverse-route-scaling/requirements.txt
python3 problems/rsa/code/reverse-route-scaling/obstruction/solve_remedy.py --detour-p 11
python3 problems/rsa/code/reverse-route-scaling/obstruction/generate_remedy.py
```

The solver input in the publication is gzip-compressed. Regeneration writes
an uncompressed SMT file. The generator writes `FourBitTopRemedy.lean` in the
new Lean project. A different valid solver witness may generate a different
certificate; the integrated verifier intentionally checks the frozen source
hashes of this publication.

See the [Lean project](../../lean/projects/reverse-route-scaling/README.md)
for the source build and all-theorem audit. See the
[paper](../../papers/reverse-route-scaling/) for proofs, hypotheses, and the
remaining uniform factor-selection problem.

## Paper tables and frozen review

```sh
python3 problems/rsa/code/reverse-route-scaling/verify_paper.py
```

This portable script checks the published PDF/TeX against the frozen visual
review receipt, recomputes the bounded route and count-table data, matches
the benchmark table, and checks all integrated Lean source hashes. It writes
[paper-data-verification.json](../../artifacts/reverse-route-scaling/paper-data-verification.json).
It does not perform or claim a new visual inspection, rerun the benchmark,
or recompile Lean. Those completed steps have separate archived receipts.
