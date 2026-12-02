# Modular partner graph: four multiplicative templates and exact orbit structure

Author: Dom the Developer

## Verified extension

TreeStructure.lean imports the already verified Algebra.lean. It uses Lean 4.35.0 and the standard library. Every statement is uniform in the bit width unless explicitly labelled as the final bounded toy certificate.

For an odd integer p, let

    F_(N,k)(p) = N * p^(-1) mod 2^k,

represented by its canonical residue. The implementation uses the finite geometric inverse from Algebra.lean. Here k >= 1 and N is odd when interpreting F as a permutation of odd residues.

## 1. Prefix isometry and involution

The formalization establishes correctness and uniqueness of the modular partner, canonical bounds, oddness, and involution. It also proves the exact prefix equivalence

    F_(N,k)(p) == F_(N,k)(r) mod 2^j
        iff p == r mod 2^j,                  0 <= j <= k.

Thus the first differing input bit is the first differing output bit. Restriction from precision k to precision j commutes exactly with F. These claims formalize the previously written compatible-prefix tree argument; they are not presented as a new efficient factor selector.

Relevant declarations: partner_involution, partner_prefix, partner_prefix_isometry, partner_first_difference.

## 2. Four multiplication-conjugacy templates

For every odd a and odd p,

    F_(a^2*N,k)(a*p) = a*F_(N,k)(p) mod 2^k.

Multiplication by a is a permutation of odd residues and preserves every common-prefix length. Hence the identity is a genuine graph transport and a compatible-prefix tree transport, not merely a relation between one selected pair.

The formalization proves the exact converse and existence classification: for odd N and M and k >= 3, there is an odd a such that

    F_(M,k)(a*p) = a*F_(N,k)(p) mod 2^k for every odd p

if and only if N == M mod 8.

Consequently the four residues 1, 3, 5, 7 supply four templates under this specific family of vertex relabellings. This is a classification under ODD MULTIPLICATIVE relabellings. It does not claim that there are four classes under arbitrary graph isomorphisms. In fact, after labels are forgotten, the three non-one classes have the same two-cycle-only shape.

Construction: compute U = F_(M,k)(N) = M/N mod 2^k. Equal classes imply U == 1 mod 8. Construct an odd a with a^2 == U mod 2^k by the root lift below. Then a^2*N == M mod 2^k and the transport identity applies.

Relevant declarations: partner_scaling_conjugacy, scaling_classes_iff_mod_eight, same_class_partner_graph_conjugacy, multiplicative_transport_iff, multiplicative_conjugacy_classes, odd_mul_mod_cancel.

## 3. Constructive square-root lift

Suppose k >= 3, r is odd, and r^2 == N mod 2^k. Put

    t = (N-r^2)/2^k,
    b = t mod 2,
    r' = r + b*2^(k-1).

Then r' is odd and (r')^2 == N mod 2^(k+1). The proof expands the square and uses that 2^(k-1) is divisible by four. Starting from r=1 at precision 3 constructs an odd square root at every finite precision whenever N == 1 mod 8.

This correction changes root bit k-1. It is not the existing two-operand next-bit rule, and it should not be described as preserving every previous root bit. It constructs a finite-precision root and is sufficient for the conjugacy theorem.

Relevant declarations: square_root_lift, one_mod_eight_has_square_root.

## 4. Exact fixed-point and orbit classification

An odd residue is fixed by F_(N,k) exactly when p^2 == N mod 2^k.

For k >= 3:

* If N != 1 mod 8, there are no fixed odd residues, and every odd residue lies in a distinct two-cycle with its partner.
* If N == 1 mod 8, there are exactly four fixed odd residues.

The latter assertion is fully formalized as existence of a duplicate-free list of length four whose membership is equivalent to being a canonical fixed residue. It is not only a bound or an existence theorem.

The proof classifies the roots of one as

    1, 1+2^(k-1), 2^k-1, 2^(k-1)-1,

then multiplies this four-entry list by any odd square root a of N. The resulting four canonical residues are all and only the fixed points.

As a written counting corollary, because there are 2^(k-1) odd residues and all other orbits have length two, the number of two-cycles is

    2^(k-2)       when N != 1 mod 8,
    2^(k-2) - 2   when N == 1 mod 8.

The exact four-entry fixed-point list, the complete membership proof, and the involution are Lean checked. The displayed general two-cycle cardinality formula is a written corollary; no finite-set orbit-counting library theorem has been added.

Relevant declarations: partner_fixed_iff_square, partner_has_fixed_point_iff, partner_two_cycle, square_one_four_residues, rootsOfOne_nodup, mem_rootsOfOne_iff, scaledRoots_nodup, mem_scaledRoots_iff, exactly_four_fixed_residues.

## 5. Consequence for an N-rooted route

The modular partner map itself satisfies

    F_(N,k)(N)=1,    F_(N,k)(1)=N mod 2^k.

Thus applying this transition directly to the root N visits the trivial N--1 orbit. It does not move to a nontrivial p--q orbit. This is a precise limitation of this proposed transition, not an impossibility theorem about every possible graph construction.

A known exact pair p*q=N does form a partner two-cycle at any sufficient width. The unsolved part is selecting that particular two-cycle from N, under the required ordinary bounds and without inserting the answer into the transition.

Relevant declarations: partner_at_one, partner_at_target, root_orbit_is_trivial.

## 6. Why the four templates do not select exact integer factors

Odd multiplication modulo a power of two preserves modular multiplication and bit-prefix structure. It does not preserve ordinary order, the interval containing the bounded factors, or equality of the unreduced integer product with N.

The final kernel-decided toy certificate exhibits this explicitly at modulus 64:

    11^2 * 7 == 15 mod 64,
    F_(7,6)(1)=7,
    F_(15,6)(11)=13, F_(15,6)(13)=11,
    11*13=143, while F_(15,6)(5)=3 and 5*3=15.

The transported simple pair 1--7 becomes 11--13, a valid modular pair whose ordinary product is 143. The actual bounded factor pair of 15 is 5--3. Both are graph edges, and conjugacy alone gives no preference for the desired one.

This extension supplies a uniform algebraic classification and a concrete state-free transition whose behavior is completely understood. It neither proves efficient factor recovery nor proves that every efficient graph construction is impossible.

## Verification

The published module is `lean/projects/reverse-route-followup/TreeStructure.lean` under the RSA directory. From the repository root, run:

```sh
python3 problems/rsa/lean/projects/reverse-route-followup/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

The integrated `lean-verification.json` and `lean-logs/Audit.log` in this artifact directory's parent record exact source hashes and public theorem axiom dependencies. Allowed foundations are `propext`, `Classical.choice`, and `Quot.sound`; no unfinished proofs, custom axioms, or native decision shortcuts are used.
