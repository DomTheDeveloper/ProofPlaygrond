# Exact all-width ANF degree of the odd modular-partner map

Research proof by Dom the Developer · December 2, 2026

## Current formal status

The written proof below is preserved from the earlier follow-up. The later
[scaling publication](../../../papers/reverse-route-scaling/) now proves this
actual all-width theorem **end to end in Lean**:
`ReverseRoutes.DegreeBridge.oddPartner_degree_all_width` in
[OddPartnerDegree.lean](../../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean),
with the `oddPartner_degree_8192` corollary in the same file.
The [new receipt](../../reverse-route-scaling/lean-verification.json) audits
196 public theorems: 128 degree, 37 routing, and 31 precision. The
[formal scope note](formal_scope.md) maps each former gap to its completed source.

The scaling work also supplies the [four-bit top-slot code-14 obstruction](../../../lean/projects/reverse-route-scaling/FourBitTopObstruction.lean),
an [exact 64-edge repair](../../../lean/projects/reverse-route-scaling/FourBitTopRemedy.lean),
and [Newton precision doubling](../../../lean/projects/reverse-route-scaling/NewtonPartner.lean)
with [supplied-operand measurements through 8192-bit precision](../../reverse-route-scaling/arithmetic/kernel_benchmark.json).
These results do not select an unknown ordinary factor from `N` alone;
an efficient uniform selector remains open.

## Theorem

For k >= 3 and odd N, regard F_N,k(p) = N p^(-1) mod 2^k as a vectorial Boolean function of the free odd-input bits p_1,...,p_(k-1). Then

    deg(F_N,k) = max(1,k-3)  if N mod8 is 1 or 7;
                 max(1,k-4)  if N mod16 is 5 or 11;
                 max(1,k-5)  if N mod16 is 3 or 13.

Degree means the maximum squarefree ANF degree of any output bit. This is a uniform all-width proof of the formerly observed pattern. It concerns the partner as a function of a free operand, not prime-factor selection from N alone, and gives no circuit-size or running-time lower bound.

## 1. Affine normalization

Negation of an odd k-bit word fixes bit zero and complements every higher bit. Set s=p_1 and p'=(-1)^s p mod2^k. Then p'=1+4x, and x_i=p_(i+2) XOR s. Thus the original free input bits are in invertible affine correspondence with (s,x).

For q=F_N,k(p), multiplication modulo four gives t=q_1=N_1 XOR s. Normalize q'=(-1)^t q=1+4y. Put

    M=(-1)^(N_1) N = 1+4a as signed integers,   m=k-2.

The product relation becomes

    x+y+4xy = a mod2^m.

Since 1+4x is odd, y is unique and equals

    G_a,m(x) = (a-x)/(1+4x) mod2^m.                       (1)

In these coordinates F becomes (s,x) -> (N_1 XOR s,G_a,m(x)). Invertible affine changes preserve vectorial algebraic degree (composition cannot increase degree, and applying the inverse gives the reverse inequality). Therefore

    deg(F_N,k)=max(1,deg(G_a,m)).                          (2)

The target classes become: N mod8 in {1,7} iff a even; N mod16 in {5,11} iff a=1 mod4; N mod16 in {3,13} iff a=3 mod4.

Use the signed integer M and integer a throughout; their bits always mean bits of their residues modulo the relevant power of two. This preserves the stated mod16 class distinctions even at k=3, when all three answers equal one. An equivalent nonnegative choice can use M modulo 2^max(k,4), rather than truncating its class information at k=3. No convergence argument is involved.

## 2. Exact partner identities

Fix a and write G_m=G_a,m. These maps commute with reduction to lower widths. The relation x+y+4xy=a is symmetric with a unique partner, so G_m is an involution. Equivalently the Möbius matrix ((-1,a),(4,1)) squares to the scalar unit matrix (1+4a)I.

The exact rational difference identity is

    G(x+u)-G(x) = -(1+4a)u / ((1+4x)(1+4x+4u)).          (3)

All denominators are odd. Thus

    G_m(x+2^(m-1)) = G_m(x)+2^(m-1) mod2^m.              (4)

Moreover each denominator factor and 1+4a equal one modulo four. For m>=2,

    G_m(x+2^(m-2)) = G_m(x)-2^(m-2) mod2^m.              (5)

These are exact modular identities, not approximations. The symmetric relation and both translation laws have been formalized in PrincipalPartner.lean.

## 3. Top-bit recurrence and invariant remainder

Equation (4) defines a Boolean function h_m of m-1 lower bits by

    (G_m(x))_(m-1) = x_(m-1) XOR h_m(x_0,...,x_(m-2)).   (6)

For m>=2 write h_m's arguments as (v,t), with v having m-2 bits and t=x_(m-2). Define A_m(v)=h_m(v,0). By (5), changing t from zero to one subtracts 2^(m-2) from the output. This toggles its highest bit exactly when its preceding bit is zero. At input v (both upper input bits zero), that preceding output bit is h_(m-1)(v). Consequently

    h_m(v,t) = A_m(v) XOR t*(1 XOR h_(m-1)(v)).           (7)

Here multiplication is AND and all sums are XOR. This is an exact decomposition of the ANF by its final variable.

Involutivity at width m implies

    h_m(G_(m-1)(z)) = h_m(z),                            (8)

because the upper input bit is XORed with h_m twice. At the next lower width,

    G_(m-1)(v,t) = (G_(m-2)(v), t XOR h_(m-1)(v)).

Use (7) in (8), together with the lower-width invariance
h_(m-1)(G_(m-2)(v))=h_(m-1)(v). The extra term cancels because b*(1 XOR b)=0 for every bit b. This gives

    A_m(G_(m-2)(v)) = A_m(v).                            (9)

The remainder is therefore invariant under a smaller partner involution. This is the main upper-bound mechanism.

## 4. ANF facts and the odd-parameter improvement

We use three elementary ANF facts:

1. A Boolean function of r variables has degree at most r.
2. Its full-degree coefficient is the XOR of its entire truth table. Every monomial omitting a variable has even weight; only the full monomial has odd weight.
3. In A(v) XOR t*B(v), terms involving t cannot cancel terms omitting t. A nonconstant degree-d monomial in B produces degree d+1. Complementing a nonconstant function changes only its constant coefficient.

When a is odd, G_r flips its least significant bit. For r>=1 it has no fixed point. As an involution, it partitions its domain into pairs. By (9), A_m is constant on each pair for m>=3, so its truth table has even weight. Since A_m has m-2 variables, fact 2 gives

    deg(A_m) <= m-3,       a odd, m>=3.                  (10)

The zero function may have degree minus infinity; every bound remains valid. Constants have degree zero. The full partner permutation at positive width has degree at least one.

## 5. Induction bases and exact degrees

Modulo four G_2(x)=a-x. If a_i are the bits of a, then

    h_1 = a_0,
    h_2(x_0) = a_1 XOR (1 XOR a_0)*x_0.                  (11)

### Case I: a even

Here h_2 is nonconstant linear. Equation (7) propagates a nonconstant degree-d monomial up to degree d+1. Hence deg(h_m)>=m-1 for m>=2. There are only m-1 variables, so equality holds. The full permutation therefore has degree max(1,m-1), including m=1.

### Case II: a=1 mod4

Now h_2=0. Invariance (9) makes A_3 constant because G_1 swaps its two inputs. Evaluating at zero gives A_3=a_2, so

    h_3(x_0,x_1) = a_2 XOR x_1.                          (12)

The remainder bound (10) and recurrence (7) inductively give deg(h_m)<=m-2 for m>=3. The nonconstant linear base (12), propagated by (7), gives the matching lower bound. Thus deg(G_m)=max(1,m-2), with the m=1,2 cases affine directly from (11).

### Case III: a=3 mod4

Here h_2=1, so the final term of (7) vanishes when m=3:

    h_3 = a_2.                                          (13)

At width four, G_2(x)=3-x mod4 complements both bits. By (9), A_4 is invariant under simultaneous complementation of its two variables. Therefore

    A_4(x_0,x_1) = a_3 XOR b*(x_0 XOR x_1)

for some bit b. To find b, evaluate G_4(1). Since 5^(-1)=13 mod16,

    G_4(1) = 13(a-1) mod16.

Writing a=3+4c, this is 10+4c mod16. Its highest bit differs from that of a=G_4(0) by one for every c mod4. Thus b=1 and

    h_4(x_0,x_1,x_2)
      = a_3 XOR x_0 XOR x_1 XOR (1 XOR a_2)*x_2.          (14)

This is nonconstant linear for every a in the class. Starting with (13)-(14), the remainder bound (10) and recurrence (7) give deg(h_m)<=m-3 for m>=4. Monomial propagation gives equality. Hence deg(G_m)=max(1,m-3); widths m<=3 are affine by (11)-(13).

Combining the three cases with affine normalization (2), m=k-2, and the residue-class table proves the stated all-width theorem.

## 6. Explicit growing witnesses

In principal coordinates, h_m contains the following coefficient-one monomial:

- a even, m>=2: x_0*x_1*...*x_(m-2).
- a=1 mod4, m>=3: x_1*x_2*...*x_(m-2).
- a=3 mod4, m>=4: x_0*x_3*x_4*...*x_(m-2).

The last product is just x_0 at m=4. At each extension, the new highest argument multiplies the prior witness. A_m omits that variable and cannot cancel it. This proves explicit growing lower bounds, in particular deg(F_N,k)>=k-5 for every odd N and k>=7.

## Verification status

The argument above is a complete written all-width proof, independent of the original finite tables. It passed two independent mathematical reviews, including the invariant-remainder argument, class-C base, and signed-parameter normalization. In the original follow-up, PrincipalPartner.lean checked the modular partner identities. DegreeStructure.lean supplied 19 public theorems covering explicit ANF coefficient trees and evaluation semantics, the ANF transform and its inverse, complement and Shannon laws, full coefficient equals truth-table parity, the even-weight degree bound, invariant-remainder cancellation, and all three conditional degree-growth inductions. Its declaration audit used only propext and Quot.sound. The [original receipt](../lean-verification.json) preserves that source inventory.

The later scaling project completes the actual bit-extraction bridge, the
fixed-point-free pairing-to-parity application, the concrete initial functions,
and the required affine normalization and degree preservation. Its
[OddPartnerDegree.lean](../../../lean/projects/reverse-route-scaling/OddPartnerDegree.lean)
therefore proves the complete original-map theorem without assuming the desired
degree bound. See the [updated formal scope](formal_scope.md) and
[scaling verification receipt](../../reverse-route-scaling/lean-verification.json)
for the exact completed source set and audited dependencies. The original
follow-up's Lean sources have not been changed by this documentation update.
