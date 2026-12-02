# Exact Routes for Reverse Prime Multiplication

## A low-bit atlas and verified next-bit structure

By **Dom the Developer** · December 2, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) ·
[Lean project](../../lean/projects/reverse-route-atlas/) ·
[Code](../../code/reverse-route-atlas/) ·
[Data and verification](../../artifacts/reverse-route-atlas/) ·
[Claim register](CLAIMS.md)

## Current status: precision doubling and scaling

The later [scaling publication](../reverse-route-scaling/) proves the actual
all-width partner-degree classification **end to end in Lean**, including the
8192-bit corollary in
[OddPartnerDegree.lean](../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean).
It also gives a [formal four-bit top-slot code-14 obstruction](../../lean/projects/reverse-route-scaling/FourBitTopObstruction.lean)
to simultaneous shortest routing and an [exact 64-edge repair](../../lean/projects/reverse-route-scaling/FourBitTopRemedy.lean)
covering all 15 pairs with the original eight-bit state word.

The new [verification receipt](../../artifacts/reverse-route-scaling/lean-verification.json)
audits **196 new public theorems: 128 degree, 37 routing, and 31 precision**.
[NewtonPartner.lean](../../lean/projects/reverse-route-scaling/NewtonPartner.lean)
proves precision doubling for a supplied odd operand; the
[measurements through 8192-bit precision](../../artifacts/reverse-route-scaling/arithmetic/kernel_benchmark.json)
evaluate that operand's modular partner. Selecting ordinary factors from `N`
alone efficiently remains open. This atlas's PDF, source proofs, finite results,
and original receipt remain the historical publication described below.

For distinct primes `p > q`, both below `2^n`, this study constructs all
Hamming-shortest routes from `N = p*q` to the packed endpoint `2^n*p+q`.
An alternative endpoint separates product roots from terminal words without
adding a data bit. The general results and the finite experiments have
explicitly different scopes.

## Completed formal results

- Every shortest one-bit route is a permutation of its differing coordinates.
- There are exactly `h!` distinct shortest vertex paths at Hamming distance `h`.
- The separated encoding adds precisely one known flip, with a proved
  shortest-path overhead of one.
- The Boolean route-mask constraints have exactly one solution under the
  distinct-semiprime promise; candidate factors need no primality assumption.
- The first four multiplication-bit identities and the fifth partner-bit
  equation hold for arbitrary operand sizes.
- An explicit modular partner formula and the unique forced next partner bit
  hold at every bit depth.
- Trajectories of a deterministic current-state rule ending at different
  absorbing terminals cannot meet.

The standalone Lean 4.35.0 project uses only the standard library. Its verifier
compiles the exact published sources and audits every public theorem. The
[receipt](../../artifacts/reverse-route-atlas/lean-verification.json) lists
source hashes, compiler identity, declaration counts, and axiom dependencies.

## A new complete three-bit decoder

The effective coordinate order **1, 4, 5, 2, 3** produces globally disjoint
shortest routes for all six distinct prime pairs below eight:

| Product | Packed factors | Route |
| ---: | ---: | --- |
| 6 | 26 | 6 → 22 → 18 → 26 |
| 10 | 42 | 10 → 42 |
| 14 | 58 | 14 → 30 → 62 → 58 |
| 15 | 43 | 15 → 47 → 43 |
| 21 | 59 | 21 → 23 → 55 → 51 → 59 |
| 35 | 61 | 35 → 33 → 49 → 53 → 61 |

An explicit transition function uses only the current six-bit word. It has
**17 active one-bit edges**, uses **23 words**, and finishes within **four
steps**. Lean proves its correctness for every proper distinct prime pair
below eight. It also proves that any six one-bit paths between those same
endpoints have total length at least 17. These are finite graph-edge optima;
they are not reversible-circuit gate counts.

The next-bit rule is constructive: after choosing one operand extension bit,
the other is uniquely determined. The free first bit remains unresolved in
general. The [follow-up paper](../reverse-route-followup/) supplied the exact
all-width Boolean-degree proof in writing and a Lean-verified five-bit decoder;
the [scaling publication](../reverse-route-scaling/) now completes the degree
formalization. The uniformly efficient general mask selector remains open.
The original PDF is preserved as the earlier research snapshot.

## Exhaustive measured coverage

The catalog includes **2,126 width-specific prime pairs** for slots of two
through eight bits, **1,632,333 explicitly listed paths** through width five,
and every shortest-interval vertex and edge explicitly through width six.
Larger route families have an exact subset-DAG representation.

A complete schedule audit finds **42 of 720** successful global orders for
the raw three-bit encoding, none for its separated encoding, and none among
the **40,320** orders at width four for either encoding. These counts are
reproducible Python measurements. The positive decoder itself is Lean checked.

The paper includes failed held-out interpolation tests and a written
ordinary-polynomial degree theorem. They are identified precisely in the
claim register. No efficient general factorization algorithm is claimed.

## Reproduce

From the repository root:

```sh
python3 problems/rsa/code/reverse-route-atlas/reproduce.py
python3 problems/rsa/lean/projects/reverse-route-atlas/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

Build the paper in this directory with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The original [reversible-prime-graph construction](../reversible-prime-graphs/)
supplies the reused prime-arithmetic foundation. The present atlas adds exact
route geometry and a concrete finite decoder. Prepared with AI assistance.
