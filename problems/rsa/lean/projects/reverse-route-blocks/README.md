# Reverse-route block proofs

By **Dom the Developer** · December 2, 2026

[Paper](../../../papers/reverse-route-blocks/) ·
[Claim register](../../../papers/reverse-route-blocks/CLAIMS.md) ·
[Integrated receipt](../../../artifacts/reverse-route-blocks/lean-verification.json)

This Std-only Lean **4.35.0** project contains **43 new public theorems**.
Its local Lake dependency is `../reverse-route-scaling`, whose earlier
dependencies supply the modular partner and block-lifting definitions.

| Module | Public declarations | Main result |
|---|---:|---|
| `AffineCount.lean` | 12 | Exact filtered-list cardinality equals two floor sums |
| `AffineMoments.lean` | 5 | Exact coordinate sum and unique-point extraction |
| `ProductWindows.lean` | 7 | Narrow product-window exactness and full-grid collapse |
| `BlockRectangles.lean` | 8 | Count and moment formulas for the actual multiplication blocks |
| `ScanGeometry.lean` | 11 | Concrete rounded-quotient update and fixed-point equivalence |

## Build and audit

From this directory, with the pinned toolchain installed:

```sh
lake build
python3 verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The verifier freshly compiles the five exact reused modules and all five
new mathematical modules into an isolated `.lake/verification` directory.
It regenerates `Audit.lean`, audits every public theorem, runs the ordinary
Lake build, and checks the frozen source hashes again. It writes a fresh
receipt and logs in `../../../artifacts/reverse-route-blocks/`.

The published run has zero warnings and audits all 43 public declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in their axiom
dependencies. No `sorry`, `admit`, added axioms, `native_decide`, or
`bv_decide` constructs occur in the checked source.

## Useful declarations

Most results are in `ReverseRoutes.CompressedCount`:

- `rectangleCount_eq_floor_sums`: exact count identity for a signed affine
  graph in a half-open rectangle.
- `rectangleCount_pos_iff`, `rectangleCount_zero_iff`,
  `rectangleCount_split`: existence, exclusion, and a correct interval split.
- `rectangleMoment_eq_floor_sums`: actual first-coordinate sum identity.
- `rectangleCount_one_extract`: the moment yields the sole matching index.
- `partnerBlock_affine`: connection to the previously proved multiplication
  block, with the true modular product condition derived internally.
- `doublingRectangleCount_floor_formula`: exact count of that block family.
- `singleton_doubling_box_exact`: conditional ordinary product equality from
  a singleton and the explicit narrow corner-window assumptions.
- `thin_grid_window_singleton`: a full-grid corner window narrower than
  `M^2` forces zero spans when both lower coordinates are at least `M`.

The scan results are in `ReverseRoutes.ScanGeometry`:

- `envelopeNext_nonterminal`: the actual ceiling/floor update equals `q-M`
  under its nonterminal and positivity hypotheses.
- `envelopeNext_terminal`: exact products fix the current grid point.
- `envelopeNext_fixed_iff`: fixed-point equivalence with exact multiplication.

## Scope of the formalization

`F` and weighted `G` are mathematical finite-list sums. This project proves
their relation to actual graph counts and coordinate sums. The fast
Euclidean floor-sum, moment, and minimum-residue implementations are separate
Python programs with written proofs and audits. Their operational correctness
and bit-cost bounds are not yet Lean theorems.

The multiplication-prefix pair and rectangle are supplied. Interpreting
coordinates as canonical high blocks requires the stated nonnegative word
bounds. The singleton-to-product theorem also requires nonnegative factor
bounds, inclusion of `N` in the corner product interval, and interval width
strictly below `M^2`. Nontriviality is a separate lower-bound condition;
no primality conclusion is asserted.

The exact scan law describes a particular update, and the window theorem
describes a particular certificate. Neither is a lower bound for arbitrary
graphs or factoring algorithms. The prime-family asymptotic argument and
4096-bit numerical experiments have separate evidence.

## Paths forward

Formalize the operational Euclidean descent, then connect a proposed global
prefix-selection rule to a proved total-cost bound. A current-word-only
decoder additionally needs a formal encoding and transition invariant.
