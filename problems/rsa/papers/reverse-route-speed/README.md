# Faster Bounded Factor Recovery

By **Dom the Developer**. December 2, 2026.

**Proofs, Measurements, Prior Work, and Limits**

[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Web page](https://domthedeveloper.com/math/problems/rsa/papers/reverse-route-speed/) · [Shared main Lean file](../../lean/RSA.lean) · [Current proof receipt](../../lean/receipts/bounded-recovery.json) · [Recomputed evidence](evidence.json)

The direct affine traversal is faster than the preceding box implementation on all 4,342 recorded case medians, including 300 held-out synthetic products. On the 100 held-out 32-bit products, the ratio of group medians is **12.299×**. The separate classical Fermat wheel is the fastest tested method by group median. Refined trial division is faster than the affine graph method by group median; none of these results establishes superiority over general prior factoring methods.

## What the paper contains

- Written proofs and a shared Lean package verifying finite affine and Fermat recovery from `N` alone under the same-width odd-prime promise.
- Constructed modular inverses, canonical-row coverage and counts, valid dyadic-tree query budgets, and explicit upper bounds in a declared arithmetic model.
- A proof that the modulus-128 wheel performs no more exact square tests than parity-only Fermat through their common first answer, or through the full interval if neither succeeds. Strict improvement for every input is false.
- Exact periodic counts and a proof that a fixed wheel retains Θ(D + 1) square tests, where D is the true midpoint's distance above ceil(sqrt(N)). Prime-pair uniqueness connects this prefix count to actual early stopping.
- A conditional factor-gap lower bound with explicit constants for the actual first-answer square-test count.
- Direct attribution to McKee's 1999 discussion of modular square screening, the official AtCoder floor-sum primitive, and Brent–Zimmermann's arithmetic analysis.
- Timing counterexamples to universal dominance, startup and memory costs, protocol departures, and a precise distinction between the current shared verification and the historical 21-theorem standalone receipt.

## Current main Lean proof scope

The Lean 4.35.0 package is imported by the shared [RSA.lean](../../lean/RSA.lean) entry point. Its bounded-recovery modules use `Std` without Mathlib. The package contains **172 public theorems: 151 additions and 21 ported arithmetic certificates**, including four summary theorems defined directly in the main file. The [package README](../../lean/RSA/BoundedRecovery/README.md) explains its scope and reproduction, and the [current verification receipt](../../lean/receipts/bounded-recovery.json) provides the declaration inventory, build evidence, and axiom audit.

| Main theorem | Verified statement |
|---|---|
| `RSA.bounded_recovery_exact` | Both finite reference recoverers take only `N` and return the exact ordered pair under the same-width odd-prime promise. The factors and their width are correctness hypotheses, not procedure inputs. |
| `RSA.bounded_recovery_square_test_bound` | On any common finite interval for an odd target, the wheel uses no more exact square tests than parity filtering, including first-answer stopping and failure. |
| `RSA.bounded_recovery_factor_gap_limit` | If the ratio is separated by `(a + 1)q <= ap` with positive integer `a`, then the actual first-answer test count `C` satisfies `2^(n - 1) < 3072 a² C`. A uniform asymptotic interpretation keeps `a` fixed. No infinite prime-family existence theorem is asserted. |
| `RSA.bounded_recovery_cost_envelopes` | The declared affine and box charge functions satisfy their quantified big-O bounds. The package proves explicit constants 4 and 20 and transfers finite row and valid-tree counts into these model budgets. |

Supporting proofs construct the inverse, derive the common factor width from the product's bit length, count the canonical row list exactly, and establish finite-search coverage and soundness. Periodicity gives exact full-block/remainder decomposition and `W <= 256 C`, `C <= W` for a prefix of length `W` ending at an accepted point. Under the prime promise, that point is the scan's first answer. A designated composite factor pair need not be the first answer, so this distinction is part of the proof.

**The cost model does not certify operational costs, even for the executable Lean references.** The affine candidate-list reference can recompute the inverse per row; the model charges one shared initialization per prefix. Primitive costs, caching and sharing, and correspondence to the Python loops and encoded wheel table remain unproved. The valid dyadic-tree conditions are also explicit hypotheses; the package does not prove that the Python predecessor and its floor-sum primitive realize them. Exact square-test comparisons do not establish universal elapsed-time superiority.

The [historical standalone project](../../lean/projects/reverse-route-speed/README.md) and its [21-theorem receipt](../../artifacts/reverse-route-speed/formal/lean-verification.json) remain available for reproducibility. They describe the earlier arithmetic-only verification, not the scope of the current shared package. Prior-work attribution and historical timings remain documentary evidence; Lean does not formalize bibliographic priority or reproduce those timings.

## Limits

The released callables accept odd `15 <= N < 2**32`. Completeness is promised for two distinct odd primes of the same bit length. The largest recovered product in the retained experiment is **4,134,093,077 = 64,817 × 63,781**, a 32-bit product. The general finite Lean theorems do not enlarge this empirical recovery result. The package separately checks the displayed multiplication and bit widths; this arithmetic certificate does not certify how the factors were obtained. No larger factor-recovery result, improved general factoring exponent, or polynomial-time selector is claimed.

## Evidence and reproduction

The [companion verifier](verify.py) reads the historical timing record; it does not execute a factorization solver or generate new timings.

```sh
python problems/rsa/papers/reverse-route-speed/verify.py
```

To reproduce the saved audit receipt:

```sh
python problems/rsa/papers/reverse-route-speed/verify.py --output /tmp/reverse-route-speed-evidence.json
```

The distributed PDF is rendered from `paper.tex` with Pandoc 3.1.11.1 and the Python `typst` package 0.15.2. With those dependencies installed, run `python build_pdf.py` from this directory. The builder preserves the source's section/theorem numbering and bibliography links. A full TeX installation can alternatively use two passes of `pdflatex paper.tex`, or `tectonic -X compile paper.tex`; pagination may differ.

The audit verifies 4,342 cases, 212,758 durations, 77 method/group summaries, 44 paired-ratio medians, and 154 recorded work-counter totals. This is a recomputation of retained records, not an independent repetition of the original runtime experiment.

[Implementation](../../code/reverse-route-speed/README.md) · [Original evidence](../../artifacts/reverse-route-speed/README.md) · [Actual-run qualifications](../../artifacts/reverse-route-speed/benchmark/RUN_ADDENDUM.md) · [Current Lean package and scope](../../lean/RSA/BoundedRecovery/README.md)

## Paths forward

Connect the implementations to the verified finite specifications, including encoded tables and shared initialization, and prove operational-cost semantics for a chosen implementation and its arithmetic primitives. Run any further comparison on a predeclared bounded synthetic workload with separate cold and warm timings. A faster global factor selector remains an open research question.
