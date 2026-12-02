# Reverse-route atlas: Lean development

By **Dom the Developer**.

Pinned compiler: **Lean 4.35.0**. Dependencies: the compiler's standard library
and the local source modules. No Mathlib installation is required.

```sh
python3 verify.py --lean /path/to/lean-4.35.0/bin/lean
```

With the pinned toolchain on PATH, `lake build` builds the library. The Python
verifier additionally audits every public theorem and writes its receipt and
logs to `problems/rsa/artifacts/reverse-route-atlas`.

| Module | Scope |
| --- | --- |
| `PrimeFoundation.lean` | Divisor-based primality, Euclid's lemma, ordered proper-factor uniqueness. Reused from the earlier reversible-prime-graph paper. |
| `RouteGeometry.lean` | Actual one-bit edges and paths, shortest-distance optimality, permutation equivalence, disjoint-orbit criterion, complete three-bit decoder and aggregate optimum. |
| `RouteCount.lean` | Exhaustive duplicate-free permutation enumeration; injective vertex traces; exactly `h!` distinct shortest vertex walks. |
| `Algebra.lean` | Unrestricted low-bit identities, signed masks, unique valid mask, modular parameterization and lifts, worked certificates. |
| `Encoding.lean` | Separated endpoint relation and its exact one-bit Hamming overhead, including a bridge to the graph path model. |
| `NextStep.lean` | Fifth partner bit, constructive forced next bit, and all-width nonlinearity from precision seven onward. |

No unproved placeholder or custom axiom is accepted. The verifier allows only
`propext`, `Classical.choice`, and `Quot.sound` in public theorem dependencies.
Finite certificates use ordinary kernel reduction rather than native proofs.
The full receipt lists every audited declaration and exact source hash.

The [claim register](../../../papers/reverse-route-atlas/CLAIMS.md) identifies
written proofs, Python measurements, and unproved conjectures outside this
formal scope. In particular, no uniform polynomial-time factor selector is
assumed or proved. The complete interval's vertex/edge counts and the ordinary
polynomial obstruction have written proofs, not Lean proofs in this project.
