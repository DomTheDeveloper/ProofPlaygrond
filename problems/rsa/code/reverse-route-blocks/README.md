# Reproduce the compressed-block results

By **Dom the Developer** · December 2, 2026

[Paper](../../papers/reverse-route-blocks/) ·
[Evidence](../../artifacts/reverse-route-blocks/) ·
[Lean proofs](../../lean/projects/reverse-route-blocks/)

These Python 3.10+ programs use only the standard library. Large-width
programs accept an affine modular graph and rectangle. The complete
factor-recovery experiment is a fixed toy audit capped below `2^20` and
accepts no external factorization target. No 4096-bit factor recovery is
implemented or claimed.

## Programs

| File | Purpose |
|---|---|
| `affine_count.py` | Signed Euclidean floor sum, exact rectangle count, and reference count-guided first-witness bisection |
| `affine_minimum.py` | Halving minimum-residue descent, a minimum-attaining index, and direct least horizontal witness |
| `floor_moments.py` | Exact floor-sum moments and singleton-coordinate extraction |
| `audit_affine_count.py` | Exhaustive small counts and bisection controls, plus 4096-bit local tests |
| `audit_affine_minimum.py` | Exhaustive small minima and witnesses, plus independently checked 4096-bit local tests |
| `compare_witness_methods.py` | Same-input comparison against the archived bisection receipt |
| `audit_floor_moments.py` | Complete small moments/singletons and large local controls |
| `audit_n_only_boxes.py` | All 4042 equal-width small prime pairs, with a matched trial baseline |
| `verify_scan_geometry.py` | Bounded quotient-update controls, slow-family examples, and the false-branch counterexample |
| `verify_paper.py` | Frozen PDF/TeX hashes, saved visual-review coverage, published data, source hashes, and Lean inventory |

## Run the numerical checks

From the repository root, these commands write fresh receipts to `/tmp`
and leave the published measurements intact:

```sh
python3 problems/rsa/code/reverse-route-blocks/audit_affine_minimum.py --output /tmp/affine-minimum-audit.json
python3 problems/rsa/code/reverse-route-blocks/audit_floor_moments.py --output /tmp/floor-moments-audit.json
python3 problems/rsa/code/reverse-route-blocks/audit_n_only_boxes.py --output /tmp/n-only-box-audit.json
python3 problems/rsa/code/reverse-route-blocks/verify_scan_geometry.py --output /tmp/scan-geometry-results.json
python3 problems/rsa/code/reverse-route-blocks/compare_witness_methods.py --reference problems/rsa/artifacts/reverse-route-blocks/counting/affine-count-audit.json --output /tmp/witness-method-comparison.json
```

The full reference count audit also includes the deliberately expensive
4096-bit bisection measurement. It took roughly 166 seconds in the archived
run, with roughly 142 seconds spent on that one witness query:

```sh
python3 problems/rsa/code/reverse-route-blocks/audit_affine_count.py --output /tmp/affine-count-audit.json
```

The matched comparison reuses the archived bisection results and makes
seven new direct measurements per archived case. It verifies identical
least witnesses. It does not rerun or synchronize the old timings. For a
fresh comparison, use the newly generated count receipt as `--reference`.

The paper checker additionally requires Poppler's `pdfinfo` and `pdftotext`:

```sh
python3 problems/rsa/code/reverse-route-blocks/verify_paper.py --output /tmp/paper-data-verification.json
```

It checks the frozen visual-review receipt and file hashes; it does not
perform or claim a new visual inspection, rerun benchmarks, or compile Lean.

## Use the local graph primitive

For `v=(3+5u) mod 16`, the least point in `2<=u<13`, `4<=v<10` is `(4,7)`:

```python
from affine_count import rectangle_count
from affine_minimum import first_rectangle_witness

count = rectangle_count(16, 3, 5, 2, 13, 4, 10)
witness = first_rectangle_witness(16, 3, 5, 2, 13, 4, 10)
assert count == 3
assert witness == (4, 7)
```

Run with this directory on the Python import path. The graph parameters are
`M,A,B,left,right,low,high`. Require `M>0`, `left<=right`, and
`0<=low<=high<=M`. Horizontal endpoints and coefficients may be signed.
The direct method also supports noninvertible and zero slopes. `None` means
the rectangle is empty; otherwise the returned first coordinate is least.

`rectangle_witness` is a separate function that minimizes a shifted residue;
it need not return the least first coordinate. Use
`first_rectangle_witness` when that ordering is required.

## What the complexity claim includes

For canonical `b`-bit parameters, counting and direct extraction have a
conservative `O(b^3)` bit-work bound. Their arithmetic round count is `O(b)`.
For arbitrarily large signed encodings, include the cost of reading and
reducing the actual inputs. A fixed number of Python integer variables is
not constant bit memory and is not a proof of a current-word-only route.

The local algorithms' written proofs are in
[COUNTING_PROOFS.md](../../artifacts/reverse-route-blocks/counting/COUNTING_PROOFS.md)
and [MOMENT_PROOF.md](../../artifacts/reverse-route-blocks/moments/MOMENT_PROOF.md).
The Lean project proves the mathematical count/moment identities,
multiplication bridge, conditional exactness, and scan geometry; it does
not yet formalize the operational Euclidean code or its machine costs.

## Paths forward

The next complete scaling test needs a justified bound on the number of
prefix classes and boxes visited. Preserve both exact product checks and
complete time measurements when comparing candidate pruning rules.
