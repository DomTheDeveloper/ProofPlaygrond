# The finite pairing-to-parity bridge

By **Dom the Developer** · December 2, 2026

`FiniteParity.lean` imports only the frozen standard-library `DegreeStructure`
module. It is compiled with Lean 4.35.0; no Mathlib dependency was introduced.

## Exact interface

Namespace: `ReverseRoutes.DegreeBridge`.

```lean
theorem invariant_parity (n : Nat) (T : Cube n → Cube n) (A : Cube n → Bool)
    (hi : ∀ x, T (T x) = x) (hf : ∀ x, T x ≠ x)
    (ha : ∀ x, A (T x) = A x) : parity n A = false

theorem invariant_anf_rank_bound (n : Nat) (T : Cube n → Cube n)
    (A : Cube n → Bool) (hi : ∀ x, T (T x) = x) (hf : ∀ x, T x ≠ x)
    (ha : ∀ x, A (T x) = A x) : rank (anf n A) ≤ n
```

`Cube`, `parity`, `anf`, and `rank` are the actual definitions from
`ReverseRoutes.Degree`. For a nonzero polynomial, rank is degree plus one;
therefore the second conclusion gives degree at most `n-1` when `n>0`.
The hypotheses are valid for any fixed-point-free involution. No parity or
coefficient-vanishing hypothesis is assumed.

## Proof structure

1. Define XOR parity of a list and prove append, map, and permutation laws.
2. On an arbitrary duplicate-free finite list closed under an involution,
   remove its head and that head's distinct partner. The remaining list is
   still closed; invariance makes the removed two Boolean values cancel.
   Strong induction on list length proves even parity.
3. Enumerate the actual recursively defined Boolean cube. Prove that its
   enumeration is complete and duplicate free, and that its list parity
   equals the recursive `Degree.parity`.
4. Apply the paired-list theorem and then the existing
   `even_weight_degree_bound` theorem.

This closes the generic finite pairing-to-parity gap used by the actual
principal-partner degree proof. The modular involution, fixed-point absence,
and invariant-remainder hypotheses are supplied separately by
`PrincipalBits.lean`. This module alone does not assert the entire degree
classification or an efficient factor selector.

## Checked receipt

- Compilation: successful, with no warnings.
- Public theorems: 10; every public theorem was audited by `#print axioms`.
- Dependencies found: Classical.choice, Quot.sound, propext only.
- No admitted proofs, custom axioms, or native decision shortcuts.
- Source SHA-256: `e4e8cd2d30bdfe4d491ec6c004e312cad220b555ddba77705fb207b172293ac6`.
- Full compiler and axiom output: `FiniteParity.log`.
- Rebuild in this workspace: `python scaling_iteration/degree/build.py FiniteParity`.

The published source files were not modified.
