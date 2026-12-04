# Formal proof scope and replay

Core Lean 4.33.1 checks the following statements. Run from the lean directory with a matching Lean executable.

| Source | Checked statement |
|---|---|
| Separator.lean | Arbitrary moduli N>1, proper-gcd test for finite trees and a one-accumulator stream; local XOR for a product of distinct primes. |
| SignatureAtoms.lean | Finite Boolean signature classes and constructible subsets; exact prime membership in the gcd/complement walk under the stated squarefreeness hypothesis. |
| DifferenceCover.lean | Every positive difference through w² occurs among 2w integer marks. Two positive periods are distinguished if and only if they differ and the smaller fits in w². |
| OrderWindow.lean | Earliest separating exponent; counting inequality for the quarter failure bound under explicit class-size hypotheses; exact arithmetic in the four sharp examples. |
| OrderStrict.lean | Exact criterion for both directions of local vanishing in a bounded exponent window. |
| ProjectedOrders.lean | Public predecessor gcd identities, coprimality of the reduced orders, and the impossibility of a common nontrivial period dividing both. |
| SignedProjection.lean | Four signed gcd identities and the resulting coprime local order quotients; see signed_projection_scope.md for the independent finite-field assumptions. |
| DivisorSieve.lean | Necessary and sufficient order test across the divisor family of L, its conditional modular form, and finite witnesses. |

```sh
lean -DwarningAsError=true -o Separator.olean Separator.lean
LEAN_PATH=. lean -DwarningAsError=true SeparatorAudit.lean
for name in SignatureAtoms DifferenceCover OrderWindow OrderStrict ProjectedOrders SignedProjection DivisorSieve
do
    lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
```

The exact finite-field probability formula additionally uses cyclicity and order counts in finite fields. The paper proves these identifications mathematically. The sharp constants beyond 3/4 and the asymptotic width lower bound use written proofs. Timings describe executable experiments.

## Full cyclic count and CRT statement

OrderGroups.lean compiles against Lean v4.33.1 and mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. It proves the finite cyclic equal-order count, the quarter failure upper bound for prime-field units, the exponent-window criterion, and its CRT transport to units modulo pq. See the source hash and verification record. From a mathlib project at the pinned commit, with OrderGroups.lean present, use:

```sh
lake env lean -DwarningAsError=true -o OrderGroups.olean OrderGroups.lean
```

All ten bundled Lean files, including SeparatorAudit, were compiled from fresh copies with warnings treated as errors for this release. Independent kernel replay with `leanchecker --verbose <module>` succeeded for each of the resulting modules.
