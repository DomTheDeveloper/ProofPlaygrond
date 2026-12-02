# Formal scope of the degree proof

By Dom the Developer · December 2, 2026

The exact all-width degree classification is a complete written theorem in `degree_theorem.md`. It has two independent mathematical reviews. It is not represented as a single end-to-end Lean theorem in this iteration.

## DegreeStructure.lean

Lean 4.35.0 compiles all 19 public theorems. The complete declaration audit reports only `propext` and `Quot.sound`; no `sorryAx`, custom axioms, `sorry`, or `admit` occurs in the proofs.

The module defines a recursive squarefree ANF coefficient tree `Poly n`. A split consists of the terms omitting the last variable and the terms multiplying it. Its `rank` is zero for the zero polynomial and one plus algebraic degree otherwise. This is an explicit degree representation, not a claim that every supplied function has a particular degree.

Verified statements establish:

- General degree bounds for coefficient trees and the improved bound when the full monomial coefficient vanishes.
- Complementing a nonconstant polynomial preserves its rank.
- The exact rank of the Shannon split `A XOR t*(1 XOR H)`.
- The invariant-remainder Boolean cancellation over an arbitrary domain.
- Three conditional all-width rank-growth theorems, taking the coefficient-tree recurrence, base rank, and (for delayed growth) zero top coefficient of each remainder as hypotheses.
- Explicit Boolean-cube evaluation and ANF transformation, with both inverse laws.
- Evaluation of complements and the ANF Shannon decomposition.
- Truth-table parity is the full-monomial coefficient.
- Even truth-table weight implies degree at most one less than the number of variables.

## PrincipalPartner.lean

This module verifies the modular principal-unit partner relation, uniqueness, involution, compatible reduction across widths, input congruence, half/quarter translations, a denominator-cleared difference identity, parity swapping for odd parameters, and absence of fixed points. The integrated `../lean-verification.json` gives the exact declaration inventory and source hashes.

## Remaining formal links

The written proof connects these ingredients, but this iteration does not formally assemble all of the following into one theorem about `F_N,k`:

1. The affine sign normalization of the odd-word input/output bit coordinates and degree preservation under those changes.
2. The bit-extraction bridge from modular half/quarter translations to the coefficient-tree recurrence.
3. The application of fixed-point-free involution pairing to the truth-table parity of each remainder.
4. The small initial bit functions and their matching degree hypotheses for the three abstract inductions.

These links are proved mathematically in the notes. Calling the complete exact-degree theorem “Lean proved” would overstate the current formalization. A precise description is: **a complete all-width written proof, supported by Lean-checked modular identities, ANF semantics, and conditional degree inductions.**
