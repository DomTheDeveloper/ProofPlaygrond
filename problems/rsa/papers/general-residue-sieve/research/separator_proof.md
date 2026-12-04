# One gcd for an arbitrary finite family

Dom the Developer · December 2026

Fix any integer N>1. For a supplied residue r, call its gcd proper when 1<gcd(N,r)<N. Normalize each residue modulo N and replace every zero by 1. A normalized leaf is a nonunit modulo N exactly when the original leaf has a proper gcd. A product modulo N is a unit exactly when each factor is a unit.

In a bottom-up product tree, cache each internal product modulo N. If the root is nonzero, choose the root as witness w. If the root is zero, follow any child whose product is zero. When both children are nonzero, their product is zero and either child can serve as w. Such a node exists, because all normalized leaves are nonzero. Each of those two children is a nonunit: an invertible left child times a nonzero right child cannot give zero. Finally compute gcd(N,w) once. Its value is proper if and only if **at least one original entry has proper gcd**.

For L≥1 leaves a full binary tree uses L−1 modular products after normalization. The selector needs at most three zero comparisons per level. With a balanced tree the depth is ceil(log₂ L), with padding by ones allowed. These bounds count arithmetic operations on integers of at most the bit length of N after reduction. Word-level costs include multiplication, reduction and the terminal gcd. An empty family can be represented by a leaf containing 1.

A sequential implementation needs a single running accumulator, initially 1. Multiply successive retained residues, modulo N. If the next product is zero, the accumulator immediately before that multiplication is the witness. If the stream ends first, the final accumulator is the witness. One terminal gcd gives the same existence criterion as the tree. This version uses O(1) modular residues of working storage beyond the generator and at most one modular product per term. It does not need a stored factor table. Under the promise N=pq with p,q distinct primes, a proper gcd is p or q. Division of N by the gcd gives the other.

For example, modulo 77 the entries [77,14] separate only at 7 and already suffice. The entries [14,22] have zero aggregate, while both entries give proper gcds. The entries [77,154] have true aggregate zero and yield no proper gcd; normalization correctly returns 1. At modulus 64 the stream [8,8,64] returns gcd 8, illustrating the arbitrary-modulus guarantee. For nonsquarefree inputs the proper gcd and its cofactor can overlap.

Lean 4.33.1 checks the root's support, one-gcd tree decoder, streaming decoder, semiprime XOR specialization, and depth bound in Separator.lean. See separator_lean_check.txt for the source hash and axiom audit. Discovery or cost of generating the residues is independent of the decoder theorem.

With the Lean 4.33.1 bin directory on PATH, run the following commands in the sibling lean directory.

```sh
lean -j1 -DwarningAsError=true -o Separator.olean Separator.lean
LEAN_PATH=. leanchecker Separator
LEAN_PATH=. lean -j1 -DwarningAsError=true SeparatorAudit.lean
```
