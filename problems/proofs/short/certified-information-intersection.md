# Certified Information Intersection and Uniqueness

December 1, 2026

## Abstract

Independent or dependent certified observations of an unknown element may be combined without an independence assumption. The intersection of their admissible sets preserves the unknown element; singleton intersections establish uniqueness. This note distinguishes validity, completeness, and evaluation cost.

## Theorem

Let X be a nonempty finite set, let x be an element of X, and let A_1, ..., A_k be subsets of X such that x belongs to A_i for every i. Set B_0 = X and B_j = B_{j-1} ∩ A_j for 1 ≤ j ≤ k.

Then x belongs to B_j for every j, and B_j ⊆ B_{j-1}. In particular, if B_k = {y}, then x = y.

**Proof.** The base case follows from x ∈ X. If x ∈ B_{j-1}, the hypothesis x ∈ A_j gives x ∈ B_{j-1} ∩ A_j = B_j. Intersection is a subset of each operand, which proves nesting. If B_k = {y}, its membership condition forces x = y. ∎

## Scope

The theorem is unconditional as a statement about certified sets. It does not assert that singleton intersections will occur, that the observations distinguish every pair of elements, or that the sets can be generated, represented, intersected, or evaluated efficiently. For instance, A_i = X for all i satisfies every preservation hypothesis but leaves B_k = X. Correctness, completeness, and computational complexity are separate requirements. No new computational complexity bound is claimed.
