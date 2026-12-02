# Formal scope of the degree proof

By Dom the Developer · December 2, 2026

## Current status: the full degree theorem is Lean proved

The [scaling publication](../../../papers/reverse-route-scaling/) completes the
formalization of the actual odd modular-partner map, including the required
affine coordinate changes, actual bit extraction, finite pairing, and concrete
induction bases. The final declarations
`ReverseRoutes.DegreeBridge.oddPartner_degree_all_width` and
`oddPartner_degree_8192` are in
[OddPartnerDegree.lean](../../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean).
They concern every odd target and every precision at least three; the 8192-bit
corollary is an instance of this universal theorem.

The new [integrated receipt](../../reverse-route-scaling/lean-verification.json)
audits **196 new public theorems: 128 degree, 37 routing, and 31 precision**.
The same publication proves the [four-bit top-slot code-14 obstruction](../../../lean/projects/reverse-route-scaling/FourBitTopObstruction.lean)
and [exact 64-edge repair](../../../lean/projects/reverse-route-scaling/FourBitTopRemedy.lean).
Its [Newton evaluator](../../../lean/projects/reverse-route-scaling/NewtonPartner.lean)
and [measurements through 8192-bit precision](../../reverse-route-scaling/arithmetic/kernel_benchmark.json)
evaluate the modular partner of a supplied odd operand. Efficient selection of
ordinary factors from `N` alone remains open; neither degree nor those timings
are a general factoring lower bound or a factor-recovery result.

## Original follow-up formalization

The sections below preserve the scope of the earlier source set and its
[original receipt](../lean-verification.json). At that release, the complete
written theorem in [degree_theorem.md](degree_theorem.md) had two independent
mathematical reviews, but the final formal connections were still separate.
Those historical limitations no longer describe the new scaling project.

### DegreeStructure.lean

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

### PrincipalPartner.lean

This module verifies the modular principal-unit partner relation, uniqueness, involution, compatible reduction across widths, input congruence, half/quarter translations, a denominator-cleared difference identity, parity swapping for odd parameters, and absence of fixed points. The integrated `../lean-verification.json` gives the exact declaration inventory and source hashes.

## Historical formal gaps and their completed connections

The original follow-up's written proof connected these ingredients, but its
Lean source set did not yet assemble the following into one theorem about
`F_N,k`:

1. The affine sign normalization of the odd-word input/output bit coordinates and degree preservation under those changes.
2. The bit-extraction bridge from modular half/quarter translations to the coefficient-tree recurrence.
3. The application of fixed-point-free involution pairing to the truth-table parity of each remainder.
4. The small initial bit functions and their matching degree hypotheses for the three abstract inductions.

At that release, the precise description was a complete all-width written proof
supported by Lean-checked modular identities, ANF semantics, and conditional
degree inductions. The scaling project now supplies every connection:

| Original gap | Completed source |
| --- | --- |
| Sign-coordinate normalization and degree preservation | [AffineNormalization.lean](../../../lean/projects/reverse-route-scaling/AffineNormalization.lean), [AffineDegree.lean](../../../lean/projects/reverse-route-scaling/AffineDegree.lean), [AffineVector.lean](../../../lean/projects/reverse-route-scaling/AffineVector.lean) |
| Actual bit extraction and recurrence | [PrincipalBits.lean](../../../lean/projects/reverse-route-scaling/PrincipalBits.lean) |
| Fixed-point-free pairing applied to actual truth-table parity | [FiniteParity.lean](../../../lean/projects/reverse-route-scaling/FiniteParity.lean), applied in [PrincipalDegree.lean](../../../lean/projects/reverse-route-scaling/PrincipalDegree.lean) |
| Concrete initial functions and exact principal-map degree | [PrincipalDegree.lean](../../../lean/projects/reverse-route-scaling/PrincipalDegree.lean) |
| Final theorem for the original odd modular-partner map | [OddPartnerDegree.lean](../../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean) |

The current description is therefore: **the exact all-width degree theorem for
the actual odd modular-partner map is proved end to end in Lean.** The original
proof notes and source files remain available as the historical construction.
