# Geometric aggregation

By **Dom the Developer**, December 2, 2026.

These programs evaluate bounded algebraic products and check exact reductions.
They do not implement a large-modulus factor-recovery workflow.

- `rsa_aggregation_round2/rectangular_product.py`: fresh rectangular geometric
  product, with `N <= 2**40` and at most `2**20` factors. The two ratios must
  be units; the starting multiplier can be a nonunit.
- `rsa_aggregation_round2/box_product.py`: geometric boxes with at most three
  axes, composite moduli and arbitrary ring-valued ratios, under explicit caps.
- The affine audit checks exact public center enclosures and window coverage.
- `rsa_aggregation_round2/quadratic_phase_audit.py`: bounded checks of blocking,
  coefficient encoding, digit lifting, homogeneous splitting and recursive
  quadratic grids. It uses direct polynomial evaluation and does **not**
  implement or time the imported fast multivariate evaluation algorithm.

The three imported polynomial, geometric and q-Pochhammer kernels are unchanged.
Their SHA-256 hashes are recorded in the measurement freeze file.

## Reproduce correctness checks

Use Python 3.10 or later. No external Python arithmetic dependency is required.
Run the corresponding audit scripts from the `rsa_aggregation_round2` directory.
The audit scripts write their own local receipts; the recorded edition is in
[`../../artifacts/geometric-aggregation/`](../../artifacts/geometric-aggregation/).

```sh
python rectangular_audit.py
python box_product_audit.py
python affine_enclosure_check.py
python quadratic_phase_audit.py
```

The frozen rectangular benchmark needs the fresh rectangular audit receipt:

```sh
python rectangular_benchmark.py --run
```

The runner refuses to overwrite an existing timing result. Use a fresh copy
for a new run. The recorded benchmark uses one warmup and three complete calls
per method and shape, rotating the order of all three methods. Construction,
validation, powers, evaluation, aggregation and tails are inside each timer.
The row-wise comparison invokes the previous method independently for every
row and is not an optimized globally shared baseline.

The theoretical quadratic-phase bound is a bit-complexity result derived from
an external multivariate evaluation theorem. No practical timing is claimed
for that theorem, and the bounded timings do not establish an RSA speedup.

[Paper and complete proofs](../../papers/geometric-aggregation/)
