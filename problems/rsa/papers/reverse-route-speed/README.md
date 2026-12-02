# Faster Bounded Factor Recovery

By **Dom the Developer**. December 2, 2026.

**Proofs, Measurements, Prior Work, and Limits**

[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Web page](https://domthedeveloper.com/math/problems/rsa/papers/reverse-route-speed/) · [Recomputed evidence](evidence.json) · [Numerical verifier](verify.py)

The direct affine traversal is faster than the preceding box implementation on all 4,342 recorded case medians, including 300 held-out synthetic products. On the 100 held-out 32-bit products, the ratio of group medians is **12.299×**. The separate classical Fermat wheel is the fastest tested method by group median. Refined trial division is faster than the affine graph method by group median; none of these results establishes superiority over general prior factoring methods.

## What the paper contains

- Complete written coverage and soundness arguments for the bounded affine and Fermat traversals.
- Conservative bit-cost bounds with the arithmetic model and the finite software cap stated separately.
- A proof that the modulus-128 wheel performs no more exact square tests than parity-only Fermat on the same interval; strict improvement for every input is false.
- A proof that a fixed periodic wheel retains Θ(D + 1) square tests, where D is the true midpoint's distance above ceil(sqrt(N)).
- Direct attribution to McKee's 1999 discussion of modular square screening, the official AtCoder floor-sum primitive, and Brent–Zimmermann's arithmetic analysis.
- Timing counterexamples to universal dominance, startup and memory costs, protocol departures, and the exact boundary of the existing 21 Lean arithmetic theorems.

## Limits

The released callables accept odd `15 <= N < 2**32`. Completeness is promised for two distinct odd primes of the same bit length. The largest recovered product in the retained experiment is **4,134,093,077 = 64,817 × 63,781**, a 32-bit product. No larger factor-recovery result, improved general factoring exponent, or polynomial-time selector is claimed.

## Evidence and reproduction

The companion verifier reads the historical timing record; it does not execute a factorization solver or generate new timings.

```sh
python problems/rsa/papers/reverse-route-speed/verify.py
```

To reproduce the saved audit receipt:

```sh
python problems/rsa/papers/reverse-route-speed/verify.py --output /tmp/reverse-route-speed-evidence.json
```

The distributed PDF is rendered from `paper.tex` with Pandoc 3.1.11.1 and the Python `typst` package 0.15.2. With those dependencies installed, run `python build_pdf.py` from this directory. The builder preserves the source's section/theorem numbering and bibliography links. A full TeX installation can alternatively use two passes of `pdflatex paper.tex`, or `tectonic -X compile paper.tex`; pagination may differ.

The audit verifies 4,342 cases, 212,758 durations, 77 method/group summaries, 44 paired-ratio medians, and 154 recorded work-counter totals. This is a recomputation of retained records, not an independent repetition of the original runtime experiment.

[Implementation](../../code/reverse-route-speed/README.md) · [Original evidence](../../artifacts/reverse-route-speed/README.md) · [Actual-run qualifications](../../artifacts/reverse-route-speed/benchmark/RUN_ADDENDUM.md) · [Lean project and scope](../../lean/projects/reverse-route-speed/README.md)

## Paths forward

Formalize whole-loop coverage and termination, connect the implementation to a specification with a cost model, and run any further comparison on a predeclared bounded synthetic workload with separate cold and warm timings. A faster global factor selector remains an open research question.
