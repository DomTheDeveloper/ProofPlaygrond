# Factoring exponents and exact divisor recovery

The modules here use Lean 4.35.0. The original driver, multiplier network and compiler are due to Isaac Rudich and Louis-Martin Rousseau. Their pinned sources and Apache license are identified in the [source register](../../../artifacts/factoring-exponents/README.md).

| Mathematical claim | Lean source and scope |
|---|---|
| One machine eventually beats every fixed root | [RootCorollary](RootCorollary.lean), including the sixth root, the threshold in the integer input and the 43-round coarse width inequality. |
| Original group schedule and literal terminal width | [Rates](../rates/). The original grid has exponent eight, a 21-round leading-width threshold, and a discrete machine-time theorem. |
| Sixth-power grid and all-length rate | [Grid cost](../grid-cost/). The driver patch is required. The proof concerns a different program. Includes an abundance comparison, the finite schedule, the logarithmic rate and the obstruction from squaring group counts. |
| Divisor prefixes and rank over the field of three elements | [Contraction](../contraction/). Field-valued prefix correction, signed Walsh identities, weight-layer tradeoffs, the round-18 coefficient certificates and exact polynomial-prefactor equivalence. |
| Weighted network, block doubling and Fermat | [OnePass](../rank-and-work/OnePass.lean) and [WeightedNetwork](../rank-and-work/WeightedNetwork.lean). Includes prime squares, the subtraction of the trivial divisor, odd-candidate coverage, stage budgets and factor recovery. |
| Gap-to-time exponents, sharp quartic prefactor and the polynomial threshold | [GapRates](GapRates.lean). The gap bound counts positions in one stream. The paper charges the other work of the executable. |
| Public triangular rank | [RankAndHints](RankAndHints.lean). The general theorem `fastCountCorrect` equates the one-square-root prefix computation with a direct count over all admissible rows. Also includes exact comparisons at ties, opposite branches on two inputs differing by one bit, ratio-hint exponents, and four-corner obstructions. |
| Independent large-number certificates | [Benchmarks](Benchmarks.lean) checks all three 2,048-bit products, both balanced gap identities, the exact positions 193 and 417, and the ordinary Fermat count for the scaled fixture. [Proth](Proth.lean) and [PrimeFixtures](PrimeFixtures.lean) establish primality. |
| Algebra used by auxiliary arguments | [FiniteModels](FiniteModels.lean) and [BoundsAndSchedules](BoundsAndSchedules.lean) give digit reordering, convolution bounds, interpolation over a field, rank products, slope and coverage inequalities, read-k parameters, cut accounting, local ratio bounds and the stationary-value identity. |
| Open factoring targets | [Questions](Questions.lean) defines polynomial factoring, cheap direction lists, prefactored difference coverage, and the proposed faster grid time. The statements introduce no assumptions into any theorem. |

## Scope of the verification

Timings and finite census results are measurements. The imported literature supplies the stated general factoring, short-interval, large-order and probabilistic results. The paper's arguments about bit cost use the stated arithmetic and access models. The C++ implementation has independent arithmetic tests. The exact optimized limit for the expected-time prefactor is proved in [ExpectedEnvelope](ExpectedEnvelope.lean). [UniformSweep](UniformSweep.lean) proves a stronger continuous-coverage obstruction for a uniform scan. [AffineBatches](AffineBatches.lean) supplies a derivative-free determinant and chord proof. The translation of those affine bounds to counting primitive points, the read-k moment estimate for arbitrary graphs and the full C++ bit-operation accounting still use arguments in the paper. [Specifications](Specifications.lean) states the finite read-k moment inequality and the hybrid cost target explicitly. The additional fourth-power-grid machine-rate target remains open in this development.

## Replay

Use the exact [upstream revision](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring/tree/c91cc3f4947caca8977e81a5d14244f73b5ae2b1), fetch its Mathlib cache, and run `lake build Solution` there. The supplementary imports include Mathlib's finite fields, Lagrange interpolation and primality tactics. Use `lake exe cache get` in the upstream checkout. From this directory run:

```sh
bash replay.sh /path/to/unmodified/upstream
bash ../rank-and-work/check_lean.sh /path/to/unmodified/upstream
bash ../rates/replay-study.sh /path/to/unmodified/upstream
bash ../contraction/replay-study.sh /path/to/unmodified/upstream
```

For [grid-cost](../grid-cost/), use a separate checkout of the same revision, apply the [driver patch](../../../artifacts/factoring-exponents/grid-cost/driver.patch) with `git apply`, then run `bash ../grid-cost/replay-study.sh /path/to/patched/checkout`. The two programs have overlapping module names and different constants.

[Paper](../../../papers/factoring-exponents/paper.pdf) · [Declarations](declarations.tsv) · [Code](../../../code/factoring-exponents/)

[All 37 displayed formulas and proof status](formula-index.md)
