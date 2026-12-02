# Reverse-route scaling: Lean 4.35.0

By **Dom the Developer** · December 2, 2026

This standard-library project contains **196 new public theorems**. It imports
the unchanged local `reverse-route-followup` project, which imports the local
atlas foundations. The aggregate import is `ReverseRouteScaling.lean`.

| Modules | Public theorems | Main result |
|---|---:|---|
| `PrincipalBits`, `FiniteParity`, `PrincipalDegree`, `AffineCoordinates`, `AffineDegree`, `AffineNormalization`, `AffineVector`, `OddPartnerDegree` | 128 | Exact degree of the original odd modular partner at all widths at least three, including the 8192-bit corollary. |
| `FourBitTopObstruction`, `FourBitTopRemedy` | 37 | Four-bit all-shortest impossibility and complete optimal 64-edge autonomous decoder. |
| `BlockLifting`, `BlockFormula`, `NewtonPartner` | 31 | Exact modular-extension family, affine high-block formula, precision-doubling inverse, and conditional weighted work bound. |

## Rebuild and audit

With the pinned toolchain available:

```sh
cd problems/rsa/lean/projects/reverse-route-scaling
lake build
lake env lean Audit.lean
```

For the complete publication verifier, from the repository root:

```sh
python3 problems/rsa/lean/projects/reverse-route-scaling/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The verifier starts a clean separate compilation directory, compiles the
exact 13 reused dependency modules and 13 new mathematical modules, compiles
the aggregate import, discovers every new public theorem, checks all 196
axiom dependencies, and runs the ordinary Lake build. Frozen source hashes
are checked before and after the build. `Audit.lean` is regenerated from
the source inventory, preventing a handpicked subset from standing in for
the full public theorem set.

The [final receipt](../../../artifacts/reverse-route-scaling/lean-verification.json)
and [audit log](../../../artifacts/reverse-route-scaling/lean-logs/Audit.log)
record a successful warning-free run. Only `propext`, `Classical.choice`,
and `Quot.sound` occur. The verifier rejects `sorry`, `admit`, added `axiom`
declarations, `native_decide`, and `bv_decide` in proof source.

## Entry points and hypotheses

- `ReverseRoutes.DegreeBridge.oddPartner_degree_all_width` uses the actual
  odd-word encoder/decoder and actual ANF semantics. It assumes an odd
  integer target and precision at least three. It no longer depends on
  unproved bit-coordinate or affine-normalization bridges.
- `ReverseRoutes.DegreeBridge.oddPartner_degree_8192` specializes that
  theorem symbolically; no large truth table is constructed.
- `ReverseRouteScaling.FourBit.exact_aggregate_optimum` proves the exact
  finite optimum for the stated top-slot encoding and disjoint one-bit
  routes. `remedy_recovers_both_factors` proves decoding on the promised
  distinct-prime domain.
- `ReverseRoutes.BlockLifting.mem_blockFamily_iff` and
  `precision_doubling_exact_family` characterize all bounded modular block
  extensions. `appendBlock_bounds` supplies the separate canonical-prefix
  word-range condition.
- `ReverseRoutes.BlockLifting.doubling_block_formula` proves the exact
  signed-carry formula for the unique second high block after the first
  high block is chosen.
- `ReverseRoutes.NewtonPartner.fastPartner_eq_partner` identifies the
  precision-doubling evaluator with the existing modular partner.
- `ReverseRoutes.NewtonPartner.stageWork_bound` proves a weighted-stage
  recurrence under its growth hypothesis. Operational bit-cost bounds
  are the paper's written analysis, not a formal machine model here.

No theorem selects a nontrivial ordinary factor from `N` alone in polynomial
time. No theorem extends the finite route certificate to an 8192-bit decoder.
The [claim register](../../../papers/reverse-route-scaling/CLAIMS.md) gives
the exact distinction between completed formal results and open scaling work.
