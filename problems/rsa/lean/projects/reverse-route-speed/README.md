# Faster Bounded Factor Recovery: Lean Project

By **Dom the Developer**. December 2, 2026.

This standalone Lean 4.35.0 project imports only `Std` and checks **21 public
arithmetic theorems** supporting the
[bounded recovery implementations](../../../code/reverse-route-speed/README.md).
It does not depend on the preceding reverse-route Lean projects.

| Module | Public theorems | Scope |
|---|---:|---|
| [DifferenceSquares.lean](DifferenceSquares.lean) | 15 | Factor certificates; odd midpoint coordinates; parity; incremental gaps; safe upper bound; residue exclusion |
| [AffineScan.lean](AffineScan.lean) | 6 | Canonical residue and operand updates; product/accumulator updates; simultaneous invariant |

[ReverseRouteSpeed.lean](ReverseRouteSpeed.lean) is the project entry point.
[Audit.lean](Audit.lean) prints the axioms of all 21 public results.
[verify.py](verify.py) builds in a clean temporary directory, checks every
axiom report, and runs the ordinary project build.

## Verification

From this directory with the pinned toolchain available:

```sh
lake build
python verify.py --lean /absolute/path/to/lean
```

The [verification receipt](../../../artifacts/reverse-route-speed/formal/lean-verification.json)
and [logs](../../../artifacts/reverse-route-speed/formal/lean-logs) record a
successful clean compilation, 21 axiom audits, and an ordinary five-job
Lake build with zero warnings. Only `propext`, `Classical.choice`, and
`Quot.sound` appear where needed. The project has no `sorry`, `admit`, added
axiom, `native_decide`, or `bv_decide` proof shortcut.

## Exact proof boundary

The theorems certify the arithmetic identities and inequalities in the
[cost-and-scope note](../../../artifacts/reverse-route-speed/formal/COST_AND_SCOPE.md).
The full finite-search completeness arguments and complexity estimates are
written mathematics. The Python loops, `isqrt` library implementation,
specific wheel bytes, and measured runtime are not proved in Lean here.

The additive affine accumulator design is proved as an optional arithmetic
optimization. The measured direct scan still uses ordinary exact product
checks; its runtime must not be assigned the optional design's bit-cost
bound. None of these local theorems proves a polynomial global factor
selector or demonstrates recovery of a 4096-bit product.

## Paths forward

Formalize coverage and termination for an explicit complete scan, then
connect an implementation to that specification. Keep an arithmetic
certificate, a loop-correctness proof, and a global complexity bound as
separate claims with their respective evidence.
