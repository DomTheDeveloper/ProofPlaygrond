---
title: "One Product, Many Characters"
subtitle: "Index maps, residue information, and the factoring boundary"
author: "@DomTheDeveloper"
date: "November 30, 2026"
lang: en-US
---

# Abstract {.unnumbered}

For a prime modulus $\ell$ that does not divide an integer $N=pq$, a primitive root gives a discrete-logarithm coordinate in which multiplication becomes addition:
$$
L_\ell(N)=L_\ell(p)+L_\ell(q)\pmod{\ell-1}.
$$
Every complex multiplicative character modulo $\ell$ is an exponential of this coordinate. Quadratic, cubic, quartic, and higher-order characters therefore belong to one classical family. We prove the precise statement, extend it to vectors of indices for arbitrary finite unit groups, and determine exactly what the product observation leaves unresolved. A unit product modulo $m$ has $\varphi(m)$ ordered decompositions into units. This is a local ambiguity statement, not a lower bound on integer factoring.

The compatible residue system of an integer belongs to the profinite ring $\widehat{\mathbb Z}$. An integer $N>1$ is not a unit in that entire ring; its unit-valued data must be restricted to moduli coprime to $N$. The resulting formulation unifies finite modular characters without claiming that every efficiently computable property is a character. We also distinguish the quadratic symbol inside Lucas congruences from the complete Lucas sequence, and the abelian elliptic-curve groups used by ECM from nonabelian representations.

Complete elementary proofs are accompanied by fresh exact checks on 11,180 unit pairs, 98,608 pair-and-order cases, and 3,000 distinct-prime products. A worked elliptic-curve calculation exposes the factor 13 of 91 through a failed inversion. All computation is finite and small, with build, setup, query, verification, and storage costs reported separately. This paper organizes established mathematics and supplies a reproducible account of its implications for the prime-pair function atlas. It does not establish a new general factoring algorithm, a factoring lower bound, or a factorization of an RSA challenge.

# The question and the scope of the answer

Suppose that $N=pq$, where $p$ and $q$ are unknown distinct primes. A search for relationships between public information about $N$ and private information about $(p,q)$ quickly produces an extensive collection of identities. Residues multiply. Quadratic symbols multiply. Roots of unity of several orders produce similar identities. It is natural to ask whether these examples are separate observations or projections of a common object.

There is an exact answer for one well-defined family: **multiplicative characters of a fixed finite unit group**. At a prime modulus, that group is cyclic, so one index coordinate generates all its characters. At a general modulus, a vector of cyclic coordinates does the same job. These statements are consequences of finite abelian group theory. The terminology of a *crossing* will mean an identity that relates a public product observation to observations of its factors; it will not silently impose a computational bound.

Three questions must remain distinct:

1. Does an algebraic identity hold for all admissible inputs?
2. Can its public side be evaluated within a specified resource budget?
3. Does the resulting value identify a factor, prune a declared candidate set, or merely describe the product already supplied?

An answer to the first question need not answer the other two. In particular, changing coordinates does not automatically produce a faster inverse map. The full integer $N$ already determines its prime factors uniquely, while computing those factors may be difficult. The finite ambiguity results below concern observations modulo a specified modulus and do not assert that the exact integer has multiple prime factorizations.

Our main statements can be summarized as follows. Let $U_m=(\mathbb Z/m\mathbb Z)^\times$, let $r$ be a unit modulo $m$, and let $\widehat U_m$ be its complex character group.
$$
\begin{aligned}
&L_\ell(xy)=L_\ell(x)+L_\ell(y)\quad(\ell\nmid xy),\\
&\chi(xy)=\chi(x)\chi(y)\quad(\chi\in\widehat U_m),\\
&\#\{(u,v)\in U_m^2:uv=r\}=\varphi(m).
\end{aligned}
$$
All character values together distinguish elements of $U_m$. They therefore describe exactly the same residue information as $r$ itself, in another representation. This equivalence of mathematical information does not make all representations equally inexpensive to compute, store, or use.

# The cyclic index map

## Definition and multiplicativity

Fix a prime $\ell$ and a primitive root $g$ modulo $\ell$. Write $h=\ell-1$. Every nonzero residue is uniquely $g^a$ for an exponent $a$ modulo $h$. Define
$$
L_{\ell,g}:\mathbb F_\ell^\times\longrightarrow\mathbb Z/h\mathbb Z,
\qquad L_{\ell,g}(g^a)=a.
$$
When the primitive root is fixed, we abbreviate this to $L_\ell$. For an integer input, the notation means first reducing the integer modulo $\ell$. There is no value $L_\ell(0)$ in this group. Thus $L_\ell(N)$ requires $\ell\nmid N$.

**Theorem 1 (index identity).** For any integers $x,y$ with $\ell\nmid xy$,
$$
L_\ell(xy)\equiv L_\ell(x)+L_\ell(y)\pmod h.
$$

*Proof.* Write $x\equiv g^a$ and $y\equiv g^b\pmod\ell$. Then $xy\equiv g^{a+b}$. Uniqueness of the exponent modulo $h$ gives the result. $\square$

No primality assumption on $x$ or $y$ was used. Substituting $x=p$ and $y=q$ gives the semiprime identity, but the statement is more general. The inverse coordinate change is also exact:
$$
x\bmod\ell=g^{L_\ell(x)}\bmod\ell.
$$
The index and the nonzero residue encode the same element of a cyclic group. A precomputed index table can make the coordinate change convenient, but the equality alone is not a discrete-logarithm algorithm for large varying moduli.

The excluded case can be useful. If a public prime $\ell<N$ satisfies $N\bmod\ell=0$, it is already a nontrivial factor. An implementation should handle this case before consulting a logarithm table. Treating zero as if it had an ordinary group index would destroy the theorem's hypotheses.

## The choice of generator

The index is not canonical. If $g'=g^t$ is another primitive root, then $\gcd(t,h)=1$ and
$$
L_{\ell,g'}(x)=t^{-1}L_{\ell,g}(x)\pmod h.
$$
Indeed, $x=(g')^a$ is the same equation as $x=g^{ta}$. A change of primitive root relabels every index by an invertible scalar. Multiplicativity survives, as do the counts of possible pairs, but particular labels such as "index 10" are meaningful only after the generator has been specified.

This observation matters when combining tables from different sources. A purported mismatch between two index computations may be a generator mismatch. Conversely, a reproducibility record should include the modulus, primitive root, treatment of nonunits, and representative range for exponents.

# Every character is a projection of the index

## Complex character values

A complex character of a finite group $G$ is a homomorphism $G\to\mathbb C^\times$. If $G$ is finite, every character value is a root of unity. For $G=\mathbb F_\ell^\times$ and $h=\ell-1$, define
$$
\chi_k(x)=\exp\left(\frac{2\pi i kL_\ell(x)}{h}\right),
\qquad k\in\mathbb Z/h\mathbb Z.
$$

**Theorem 2 (complete cyclic character family).** The functions $\chi_k$ are exactly the complex characters of $\mathbb F_\ell^\times$.

*Proof.* The index identity shows that each displayed function is multiplicative. Conversely, if $\chi$ is any character, then $\chi(g)^h=\chi(g^h)=\chi(1)=1$. Hence $\chi(g)=\exp(2\pi i k/h)$ for some $k$ modulo $h$. For $x=g^a$, the homomorphism law forces $\chi(x)=\chi(g)^a=\chi_k(x)$. $\square$

For a divisor $d\mid h$, a useful subfamily is
$$
\chi_{d,k}(x)=\exp\left(\frac{2\pi i kL_\ell(x)}d\right),
\qquad k\in\mathbb Z/d\mathbb Z.
$$
The character with $k=1$ has order exactly $d$; the general member has order $d/\gcd(d,k)$. Its exponent label is $kL_\ell(x)\bmod d$. Thus the cubic, quartic, quintic, and other orders are not additional algebraic mechanisms. They are quotient coordinates of the same cyclic index. This is classical character theory, not a new character construction [1].

## Exact finite-field values without logarithms

There is a computational distinction between an exponent label and a root-of-unity value. Put
$$
z_d=g^{h/d}\pmod\ell,\qquad
c_d(x)=x^{h/d}\pmod\ell.
$$
Then $z_d$ has order $d$ and
$$
c_d(x)=z_d^{L_\ell(x)}\pmod\ell,
\qquad c_d(xy)=c_d(x)c_d(y)\pmod\ell.
$$
The value $c_d(x)$ is an exact element of the order-$d$ subgroup of $\mathbb F_\ell^\times$. Modular exponentiation computes it without finding $L_\ell(x)$. Labeling that value as an integer exponent modulo $d$ is a separate discrete-logarithm problem in the subgroup, or a lookup when a suitable table is already built.

This distinction prevents an artificial cost barrier. Evaluating an order-$d$ finite-field character does not require a full logarithm table of size $\ell$. Conversely, writing an arbitrary large-modulus discrete log as an integer does not become inexpensive merely because its exponential is easy to evaluate. The representation of the output is part of the computational problem.

For $d=2$ and odd $\ell$, $c_2(x)$ is Euler's criterion value, identified with $+1$ or $-1$. For $d=h$, $c_h(x)=x$: the largest finite-field character simply returns the original nonzero residue. Calling this value a "full character" adds no information beyond the residue.

# How the character orders fit together

If $d\mid e\mid h$, the exponent label modulo $d$ is the reduction of the label modulo $e$. In finite-field values,
$$
c_d(x)=c_e(x)^{e/d}\pmod\ell.
$$
Thus recording a character of order $e$ already determines its divisor-order characters. A catalogue should distinguish a new implementation or output representation from a new independent constraint.

**Theorem 3 (combined orders).** Let $d_1,\ldots,d_s$ divide $h$ and put $D=\operatorname{lcm}(d_1,\ldots,d_s)$. The list
$$
\big(L_\ell(x)\bmod d_1,\ldots,L_\ell(x)\bmod d_s\big)
$$
determines exactly $L_\ell(x)\bmod D$. Each compatible list has $h/D$ lifts to an index modulo $h$.

*Proof.* Two integers have the same listed residues precisely when their difference is divisible by every $d_j$, equivalently by $D$. A residue modulo $D$ has exactly $h/D$ representatives modulo $h$, because $D\mid h$. Existence of a representative is automatic for a list actually obtained from an index. Arbitrary supplied lists must satisfy the usual compatibility conditions modulo $\gcd(d_i,d_j)$. $\square$

For example, at $\ell=13$, the group order is 12. Orders 3 and 4 together recover the full index because their least common multiple is 12. Orders 2 and 4 together retain only the index modulo 4. Listing the order-2 character again does not double the available constraint.

Take $N=77=7\cdot11$, $\ell=13$, and $g=2$. Direct powers give
$$
L_{13}(7)=11,\qquad L_{13}(11)=7,\qquad
L_{13}(77)=6\pmod{12}.
$$
The finite-field character values are:

| Order $d$ | $c_d(7)$ | $c_d(11)$ | $c_d(77)$ | Product check modulo 13 |
|---:|---:|---:|---:|:---|
| 2 | 12 | 12 | 1 | $12\cdot12\equiv1$ |
| 3 | 9 | 3 | 1 | $9\cdot3\equiv1$ |
| 4 | 5 | 5 | 12 | $5\cdot5\equiv12$ |
| 12 | 7 | 11 | 12 | $7\cdot11\equiv12$ |

Each row follows from the same index sum $11+7\equiv6\pmod{12}$. The cubic and quartic values use different quotients, and together their exponent labels recover the full product index. They still do not select the two summands that produced it.

# General moduli require vectors of indices

## Finite abelian groups

For any integer $m\ge2$, the unit group $U_m$ is finite and abelian. A decomposition into cyclic groups gives
$$
U_m\cong C_{r_1}\times\cdots\times C_{r_t}.
$$
After choosing generators for these factors, write
$$
\mathbf L_m(u)=\big(a_1\bmod r_1,\ldots,a_t\bmod r_t\big).
$$
Then $\mathbf L_m(uv)=\mathbf L_m(u)+\mathbf L_m(v)$ component by component. The scalar index at a prime is the case $t=1$.

**Theorem 4 (characters in cyclic coordinates).** Every complex character of $U_m$ is of the form
$$
\chi_{\mathbf k}(u)=
\exp\left(2\pi i\sum_{j=1}^{t}\frac{k_j a_j}{r_j}\right),
\qquad k_j\in\mathbb Z/r_j\mathbb Z.
$$

*Proof.* A homomorphism on a direct product is the product of its restrictions to the cyclic factors, since an element is the product of its component elements. Apply Theorem 2 to each cyclic factor. Every displayed function is a homomorphism by componentwise additivity. $\square$

The choice of cyclic decomposition is part of the coordinate system. It need not be unique, and the resulting vector need not have one canonical scalar replacement. In particular, $U_8=\{1,3,5,7\}$ is isomorphic to $C_2\times C_2$. Every nonidentity element squares to 1, so there is no element of order 4 and no primitive root modulo 8. Treating all prime powers as if their unit groups were cyclic would miss this example.

## Prime powers and CRT

For an odd prime $r$, $U_{r^a}$ is cyclic of order $r^{a-1}(r-1)$. One way to understand the lifting step is to choose a primitive root modulo $r$ whose $(r-1)$st power is not 1 modulo $r^2$. If a chosen lift fails that test, adding $r$ to it changes the first nonzero coefficient modulo $r^2$ and supplies a suitable lift. The binomial theorem then shows that its order gains a factor $r$ at each further power of the modulus.

At powers of two, the pattern is different. For $a\ge3$,
$$
U_{2^a}\cong C_2\times C_{2^{a-2}},
$$
with coordinates supplied by $-1$ and 5. The powers of 5 are exactly the units congruent to 1 modulo 4. The valuation identity
$$
v_2\big(5^{2^j}-1\big)=j+2
$$
shows that 5 has order $2^{a-2}$ modulo $2^a$. To verify the identity, start from $5-1=4$ and repeatedly factor a difference of squares; after the first step, the additional factor is 2 times an odd integer. Multiplication by $-1$ gives the other odd residue class modulo 4. The cases $a=1,2$ are handled separately.

If $m=\prod_j r_j^{a_j}$ is its prime-power factorization, the Chinese remainder theorem supplies
$$
U_m\cong\prod_j U_{r_j^{a_j}}.
$$
This describes the general vector of indices. A computational use of this description must charge for obtaining the factorization of $m$ unless it is supplied, built into a fixed small modulus, or found as part of the declared setup. A structural theorem is not permission to treat the factorization of a large variable modulus as free.

# All characters recover the residue, and no more than it

**Theorem 5 (character separation).** If $u,v\in U_m$ are distinct, some character $\chi$ satisfies $\chi(u)\ne\chi(v)$.

*Proof.* In cyclic coordinates, $u$ and $v$ differ in at least one coordinate, say coordinate $j$. Choose the character with $k_j=1$ and all other $k_i=0$. The distinct exponents modulo $r_j$ give distinct $r_j$th roots of unity. $\square$

Consequently, the full character-value vector is an injective encoding of a unit residue. Every entry of the vector is already a function of that residue. It follows that the two observations are mathematically equivalent: either one determines the other once the group and coordinate conventions are fixed.

There is also an exact reconstruction identity. For $u,v\in U_m$,
$$
\frac1{|U_m|}\sum_{\chi\in\widehat U_m}\chi(u)\overline{\chi(v)}
=\begin{cases}1,&u=v,\\0,&u\ne v.\end{cases}
$$
To prove it, express the sum in cyclic coordinates. It factors into one sum for each coordinate. A coordinate with zero exponent difference contributes its group order. A coordinate with nonzero difference contributes a vanishing geometric series. Multiplying the factors gives the claimed expression.

This does not mean that only characters can describe residue information. In fact, every function $F:U_m\to\mathbb C$ is a linear combination of the characters:
$$
F(u)=\sum_{\chi\in\widehat U_m}\widehat F(\chi)\chi(u),
\qquad
\widehat F(\chi)=\frac1{|U_m|}\sum_{v\in U_m}F(v)\overline{\chi(v)}.
$$
Substitution and the reconstruction identity prove the formula. A function may require many nonzero coefficients, and computing or storing them may be expensive. Thus "has a character expansion" is a broad algebraic statement, not an efficiency certificate. The useful special property of a single character is its multiplicative law, which most functions do not satisfy.

The exact scope of universality is therefore: *characters generate the multiplicative homomorphisms of the chosen finite abelian group, and form a linear basis for all complex functions on that finite group*. This says nothing by itself about all public functions of an unbounded integer, their circuit sizes, or the fastest way to extract its factors.

# The exact size of a product fiber

For a unit residue $r\in U_m$, define the ordered product fiber
$$
\mathcal F_m(r)=\{(u,v)\in U_m^2:uv=r\}.
$$

**Theorem 6 (unit product fiber).** The map
$$
u\longmapsto(u,u^{-1}r)
$$
is a bijection from $U_m$ to $\mathcal F_m(r)$. Hence $|\mathcal F_m(r)|=\varphi(m)$.

*Proof.* Each displayed pair has product $r$. Two such pairs are equal only if their first entries agree, so the map is injective. Conversely, from $uv=r$ one obtains $v=u^{-1}r$, proving surjectivity. $\square$

Every possible unit still occurs as a first coordinate. Knowing the full product residue, or equivalently all its character values, does not select one first residue without additional conditions. This is an exact statement about the declared fiber.

For $\ell=31$ the index group has order 30. If the product index is 10, its ordered index decompositions are exactly
$$
(a,10-a\bmod30),\qquad a=0,1,\ldots,29.
$$
There are **30 ordered pairs**. The equal-coordinate pairs solve $2a\equiv10\pmod{30}$ and are $(5,5)$ and $(20,20)$. Removing them leaves 28 ordered pairs. Identifying the two orders instead gives $(30+2)/2=16$ unordered pairs. A count of 29 requires some additional restriction; it is not the unrestricted product-fiber count.

Distinct integer primes can have equal indices modulo $\ell$, because distinct primes can occupy the same nonzero residue class. Thus excluding equal index pairs is not justified merely by assuming $p\ne q$. Likewise, the integer ordering $q<p$ does not select an ordering of the two residue labels. The modular count and the integer factor promise are different constraints.

For an arbitrary finite group, the same fiber bijection remains valid: knowing a product does not algebraically determine its two factors. Commutativity is needed for the particular character description used above, but not for this elementary count. Replacing an abelian group by a nonabelian group would not, by itself, remove product ambiguity.

# Several moduli and the integer lifting problem

Suppose $m_1,\ldots,m_s$ are pairwise coprime and each is coprime to $N$. Put $M=\prod_j m_j$. CRT identifies the product of the local unit groups with $U_M$. The separate residue constraints
$$
u_jv_j\equiv N\pmod{m_j}
$$
are equivalent to one product constraint modulo $M$, whose fiber has size
$$
\varphi(M)=\prod_j\varphi(m_j).
$$
Storing local tables can be much cheaper than materializing their full Cartesian product. This is a real representation advantage. It does not imply that all integer lifts consistent with the local conditions have already been inspected or that the desired lift has been selected.

For example, if the smaller factor is known to lie in an interval $[A,B]$, an admissible residue $u\bmod M$ has candidate lifts
$$
q=u+tM,\qquad
\left\lceil\frac{A-u}{M}\right\rceil\le t\le
\left\lfloor\frac{B-u}{M}\right\rfloor.
$$
The interval may eliminate many residues or leave at most one lift per residue. Yet Theorem 6 allows every unit first residue in the absence of those additional restrictions. Building a large modulus and demonstrating uniqueness *conditional on the correct residue* does not supply that residue.

This separates three costs that are often combined informally: representing local constraints, enumerating or searching their feasible lifts, and verifying a proposed integer factor. CRT reduces the first task and can help with the second. Its algebraic correctness does not bound the number of candidates an algorithm will visit.

**Why this is not a factoring lower bound.** The exact integer $N$ contains more information than a fixed residue $N\bmod M$. A factoring algorithm may use magnitude, comparisons, integer arithmetic, lattice constructions, adaptive moduli, or other features of $N$. Theorem 6 neither excludes those methods nor proves that they must enumerate the entire fiber. Any claimed lower bound must specify the algorithmic model and show why information outside that observation is unavailable or ineffective.

The conclusion for the atlas is constructive: tag this family as an exact modular product representation, record the observation it preserves, and charge separately for any proposed rule that selects among possible factor residues or lifts. That leaves room for useful heuristics while preventing a repackaging of the same constraint from being counted as a new source of factor information.

# The profinite formulation

## Compatible residues form a ring

The profinite integers are the inverse limit
$$
\widehat{\mathbb Z}=\varprojlim_{m\ge1}\mathbb Z/m\mathbb Z,
$$
where compatibility means that a residue modulo $n$ reduces to the recorded residue modulo $m$ whenever $m\mid n$. An ordinary integer has the compatible image
$$
\iota(N)=(N\bmod m)_m.
$$
Addition and multiplication are componentwise, so
$$
\iota(pq)=\iota(p)\iota(q).
$$
This is the natural universal statement for *all residue maps*. It lives in a profinite ring, not automatically in its group of units. The inverse-limit viewpoint is standard; it describes a compatible family of finite observations [2].

**Proposition 7 (ordinary integers that are profinite units).** The image of an ordinary integer $n$ belongs to $\widehat{\mathbb Z}^{\times}$ if and only if $n=1$ or $n=-1$.

*Proof.* The images of $1$ and $-1$ are units in every quotient ring. If $n=0$, its image is not a unit modulo 2. If $|n|>1$, choose a prime divisor $r$ of $n$. Its residue modulo $r$ is zero and therefore not invertible. A unit in the inverse limit would have an invertible image in every quotient, giving a contradiction. $\square$

In particular, a semiprime $N>1$ is not an element of the full group $\widehat{\mathbb Z}^{\times}$. Describing it as such discards the exact primes at which it is a nonunit.

## Units away from the divisors of $N$

For a fixed $N$, one may instead restrict to moduli coprime to $N$:
$$
U^{(N)}=\varprojlim_{\gcd(m,N)=1}U_m.
$$
Then $(N\bmod m)_{\gcd(m,N)=1}$ is a compatible unit-valued system. Its factors $p$ and $q$ also have unit residues at all those moduli, and the multiplicative identity holds componentwise. A proposed modulus can be screened using $\gcd(m,N)$ without being given the factorization of $N$.

This restricted object depends on $N$. It does not supply a single canonical scalar logarithm. The finite groups may require several coordinates, generator choices change labels, and an infinite compatible system is not a finite data structure that an algorithm can read in one step. Any computation uses a declared finite selection of moduli and incurs the costs of accessing it.

A Dirichlet character modulo $m$ is a character of $U_m$ extended to integers by zero on nonunits. With this convention,
$$
\chi(pq)=\chi(p)\chi(q)
$$
holds for all integers, including the case where $m$ shares a factor with $pq$. When a factor is a nonunit, both sides vanish. The group logarithm remains undefined there; extending a character by zero is not the same operation as extending a logarithm.

# Quadratic symbols and the portion of Lucas theory they control

## Legendre, Jacobi, and fixed discriminants

At an odd prime modulus,
$$
\left(\frac{x}{\ell}\right)=(-1)^{L_\ell(x)}
\qquad(\ell\nmid x).
$$
This is the order-2 character. If an odd positive denominator has factorization $m=\prod_j r_j^{e_j}$, the Jacobi symbol is
$$
\left(\frac{x}{m}\right)=\prod_j
\left(\frac{x}{r_j}\right)^{e_j}.
$$
It is therefore a character on $U_m$, possibly trivial on some components. The symbol can also be computed by reciprocity and the Euclidean algorithm, without first factoring its denominator. An efficient evaluation method need not use the cyclic coordinate construction used in its proof.

The roles of numerator and denominator should not be interchanged silently. The function $x\mapsto(x/m)$ for fixed $m$ is the character just described. A function with a varying denominator is a different input problem. A standard precise formulation uses a fixed fundamental discriminant $D$: the Kronecker symbol $n\mapsto(D/n)$ is a Dirichlet character modulo $|D|$. Quadratic reciprocity connects these descriptions. The supplementary signs are characters associated with the small moduli 4 and 8.

None of these statements says that a Jacobi value identifies the Legendre values at the unknown factors individually. For odd distinct primes and a numerator coprime to $N$, a Jacobi value $+1$ is compatible with two positive local signs or two negative local signs. This familiar ambiguity is another product fiber, here in a two-element sign group.

## Lucas sequences need more than the sign

Let $U_0=0$, $U_1=1$, and
$$
U_{n+2}=P U_{n+1}-Q U_n,
\qquad D=P^2-4Q.
$$
For a prime $\ell\nmid 2QD$, let $\alpha,\beta$ be the distinct roots of $X^2-PX+Q$ in $\mathbb F_{\ell^2}$. Then
$$
U_n=\frac{\alpha^n-\beta^n}{\alpha-\beta}
$$
in that field, as follows by checking the initial values and recurrence.

If $D$ is a square modulo $\ell$, both roots lie in $\mathbb F_\ell$, so $(\alpha/\beta)^{\ell-1}=1$. If $D$ is a nonsquare, Frobenius interchanges the roots, giving $(\alpha/\beta)^\ell=\beta/\alpha$ and hence $(\alpha/\beta)^{\ell+1}=1$. In either case,
$$
U_{\ell-(D/\ell)}\equiv0\pmod\ell.
$$
This proof displays exactly where the quadratic character appears: it controls whether Frobenius fixes or exchanges the two roots, and thus which of $\ell-1$ or $\ell+1$ annihilates their ratio.

The full sequence $n\mapsto U_n$ is not generally a multiplicative character. For the Fibonacci sequence, $P=1$ and $Q=-1$, while
$$
F_6=8\ne F_2F_3=1\cdot2.
$$
Lucas identities can involve recurrences, traces, powers, and algebraic tori. Their quadratic discriminant signs fit the order-2 character family. Classifying every Lucas-related observation as merely $L_\ell\bmod2$ would erase the rest of this structure.

# What efficient computation does not classify

There is no proved equivalence here between "cheap crossing" and "single linear functional of an index." Even at a fixed small modulus, inexpensive functions need not be characters. Define $f(n)=n+1\pmod5$. For the distinct primes 2 and 7,
$$
f(14)=0,\qquad f(2)f(7)=3\cdot3=4\pmod5.
$$
So this efficiently computable function does not obey the character product law. Nevertheless it has the public/private identity $f(N)=pq+1\pmod5$, and, when restricted to $U_5$, it has the general Fourier expansion of Section 6. Neither observation turns it into a single character.

There are also multiplicative public functions outside the finite periodic setting. For fixed $k$, the map $n\mapsto n^k$ is a homomorphism on positive integers under multiplication. It is not a character of one fixed finite residue group. Similarly, a fixed-prime valuation satisfies $v_r(xy)=v_r(x)+v_r(y)$ and records nonunit information that an ordinary unit-group logarithm omits.

Conversely, an algebraic homomorphism does not come with an automatic polynomial-time evaluation rule in every representation. The discrete-logarithm label in a large varying group is the central example. Costs depend on modulus size, precomputation, the requested label or value, and the input representation of the map.

Two proposed "trapped" examples also require precise statements.

**A factor sum is sufficient.** If $s=p+q$ is supplied exactly, then
$$
p,q=\frac{s\pm\sqrt{s^2-4N}}2.
$$
The discriminant is $(p-q)^2$, so an exact integer square root recovers the factors. This proves a reduction from factoring to computing that particular extra measurement; it does not prove that every noncharacter has the same difficulty.

**Cubic residuosity need not be a factoring oracle.** Under the promise $p\equiv q\equiv2\pmod3$, every unit modulo $N=pq$ is a cube. Indeed, cubing is a bijection on each cyclic group of orders $p-1$ and $q-1$, since 3 is coprime to both orders. CRT gives the same conclusion on $U_N$. Deciding whether a supplied unit is a cube is then the constant answer "yes" under that promise. Computing a cube root, deciding residuosity under another promise, and obtaining a particular factor's character value are different problems.

Claims involving sums of two squares, representation counts, or higher-power symbols should similarly specify the exact output and promises. Some additional measurements suffice for factoring; others reveal only a residue constraint; some become trivial in a restricted family. The classification cannot be inferred from the word "character" alone.

# An explicit cost model

## Parameters and the six-component record

Let $b$ be the bit length of $N$ and $t$ the bit length of a selected prime modulus $\ell$. We count arithmetic and output bit costs on a random-access machine, using schoolbook bounds for concrete upper bounds. The table model permits addressing an array entry directly; it is not a claim that a sequential-tape machine can find an arbitrary entry without scanning. Write $\mathsf M(t)=O(t^2)$ for a $t$-bit modular multiplication including reduction, and $\mathsf R(b,t)=O(bt)$ for reducing a $b$-bit input modulo a $t$-bit modulus when $b\ge t$. A modular power with a $t$-bit exponent uses $O(t\mathsf M(t))$ bit operations by repeated squaring.

For each method record
$$
\mathcal C=(T_{\rm build},T_{\rm setup},T_{\rm online},
T_{\rm verify},S_{\rm index},S_{\rm peak}).
$$
Build is reusable work determined by the chosen modulus and representation. Setup is work specific to a new $N$. Online time begins only after that setup. Verification checks the stated output; verifying a character label and verifying an integer factor are distinct tasks. Index and peak storage are measured in bits in the asymptotic model, and explicitly labeled bytes in the implementation report.

In a word-RAM discussion, let a word hold a residue or table address. After reduction, a dense table lookup uses a constant number of word operations. This does not make reading a $b$-bit input, reducing it, or emitting an unbounded list of outputs constant time. Charging for the bits read or written, a $t$-bit label alone costs $\Omega(t)$.

## Building and using a full index table

Given a certified primitive root $g$, enumerate
$$
1,g,g^2,\ldots,g^{\ell-2}\pmod\ell
$$
and store the inverse table from residue to exponent. The build takes $O(\ell\mathsf M(t))$ bit operations and $O(\ell t)$ packed bits. Checking that the cycle visits every nonzero residue also certifies the supplied root for this small-table construction. For each new $N$, reduce modulo $\ell$, handle zero, then read the table.

| Stage | Full index table, supplied root |
|:---|:---|
| $T_{\rm build}$ | $O(\ell\mathsf M(t))$, including complete cycle validation |
| $T_{\rm setup}$ | $\mathsf R(b,t)$ to reduce the new input |
| $T_{\rm online}$ | $O(t)$ to read and emit the label with random access |
| $T_{\rm verify}$ | $O(t\mathsf M(t))$ to check $g^L$ against the residue |
| $S_{\rm index}$ | $O(\ell t)$ packed bits |
| $S_{\rm peak}$ | $O(\ell t+b)$ packed bits for one input and its index |

If a primitive root must be found, its search belongs in build time. A common route factors $h=\ell-1$ and tests candidates $g$ using $g^{h/r}\not\equiv1\pmod\ell$ for every prime divisor $r\mid h$. If $F(h)$ is the factorization cost and $C_g$ candidates are tried, this adds
$$
F(h)+O\big(C_g\,\omega(h)\,t\mathsf M(t)\big).
$$
Here $\omega(h)$ is the number of distinct prime divisors. No polynomial bound for factoring an arbitrary growing $h$ is assumed. Trial division supplies a finite upper bound if desired. The verifier uses specified small roots and validates their complete cycles instead of hiding a root search in setup.

## Projections, direct values, and candidate checks

Once a full index is available, each exponent label modulo $d\mid h$ is an ordinary reduction. For $s$ requested orders, a conservative schoolbook bound is $O(st^2)$ bit operations, with $O(st)$ output bits. In a suitable word-RAM these are $O(s)$ word operations. Output size prevents a claim that an arbitrarily long character catalogue is emitted for free.

A direct finite-field character $c_d(N)$ needs no logarithm index. With the exponent $h/d$ supplied, its six-component record can be taken as
$$
\big(0,\mathsf R(b,t),O(t\mathsf M(t)),
O(t\mathsf M(t)),0,O(b+t)\big),
$$
where verification recomputes the modular power. A size-$d$ table can label the output by an exponent of $z_d$ if such labels are needed. Build and storage then scale with that subgroup table, not necessarily with all $\ell-1$ residues.

Testing one proposed factor $a$ requires checking $1<a<N$ and whether $a\mid N$, followed by multiplication to confirm a returned pair. These are polynomial-time integer operations. A search that makes $K$ such tests must charge for $K$; a fast final certificate does not make its discovery free. The fiber theorem does not force $K=\varphi(m)$ for every conceivable algorithm, but it prevents declaring that the product constraint itself has already selected a candidate.

# Precomputation, reuse, and the atlas interface

For a fixed shared index used on $Q$ distinct inputs, the first answer costs
$$
T_{\rm first}=T_{\rm build}+T_{\rm setup}+T_{\rm online}+T_{\rm verify},
$$
and the mean charged time per input is
$$
\overline T_Q=\frac{T_{\rm build}}Q+
T_{\rm setup}+T_{\rm online}+T_{\rm verify}
$$
when the per-input terms are uniform. If they vary, replace them by their arithmetic means. Peak memory is a maximum over the execution and does not divide by $Q$. The shared index occupies its full storage throughout reuse.

A modulus that is fixed independently of $b$ is one regime. A modulus polynomial in $b$ is another, where a dense table may still have polynomial size. A modulus comparable to $N$ produces a table exponential in $b$. Each is a valid declared experiment; none should inherit the complexity label of another regime.

For several small moduli, table-build time and index storage add across the moduli. By contrast, explicitly materializing every combined CRT residue tuple can multiply their cardinalities. A compressed or implicit representation may avoid that expansion while preserving the same constraints. Its success should be measured by actual query work, candidate reduction, and verified factor recovery, rather than by the number of algebraically equivalent expressions it can print.

Direct precomputation of factors over a declared finite input range is also an admissible algorithmic choice. Its answer lookup may be fast, but its build includes generating or factoring the covered inputs, its index must store enough to identify them and their answers, and out-of-range inputs are misses. A residue table and a table of factor answers are different objects and should be labeled accordingly.

A suitable public atlas entry for this family can contain the modulus, generator, input residue, index, requested character orders, finite-field values, and the cost record. It should report a factor only when a separate check produces one, such as a nontrivial gcd or an exact integer division. An informative index record need not claim a successful factorization.

The companion program implements this separation for finite verification. Its input-only lookups receive $N$ and the already built small tables. Known prime factors appear only in generation and correctness checks. The saved cohort is evidence for testing identities, not a factor-answer index consulted by the lookup.

# Elliptic curves: a different construction with abelian groups

Let $N=pq$ with distinct odd primes, and let
$$
E:y^2=x^3+Ax+B
$$
have discriminant $\Delta=-16(4A^3+27B^2)$ coprime to $N$. The reductions at both primes are nonsingular elliptic curves. Their point groups are abelian. The Frobenius endomorphism and its action on other algebraic objects can carry additional structure, but the elliptic-curve groups used by ECM are not a first "nonabelian rung" above residue characters.

**Theorem 8 (elliptic CRT).** For the full projective elliptic-curve group over $\mathbb Z/N\mathbb Z$,
$$
E(\mathbb Z/N\mathbb Z)\cong E(\mathbb F_p)\times E(\mathbb F_q),
$$
and therefore
$$
\#E(\mathbb Z/N\mathbb Z)
=\#E(\mathbb F_p)\,\#E(\mathbb F_q).
$$

*Proof.* CRT identifies the base ring with $\mathbb F_p\times\mathbb F_q$. Reducing a projective point gives one point over each field. Conversely, choose projective coordinates for the two field points and combine their coordinates by CRT; the resulting triple is unimodular because its reduction at each field is nonzero. The curve equations hold componentwise. Changing either representative by a nonzero scalar corresponds to multiplication by a unit of the product ring, so the construction is well defined on projective points. The elliptic-curve group operations commute with reduction, giving a group isomorphism. Taking cardinalities proves the formula. $\square$

The phrase **full projective group** matters. Affine solutions modulo $N$, with one extra global point at infinity, omit points that are at infinity at one prime and affine at the other. For example, if the local group orders are $a$ and $b$, the affine solutions number $(a-1)(b-1)$. Adding one point gives $(a-1)(b-1)+1$, which is generally smaller than $ab$. The missing mixed points are precisely relevant to factor exposure.

This point-count product is a CRT identity, not a Dirichlet character identity in $N$. Changing the prime changes the field and the curve's point count. A valid CRT factorization of a construction need not belong to the fixed finite character family of Theorem 2.

# How a mixed elliptic-curve point exposes a factor

**Proposition 9 (mixed infinity certificate).** Suppose a projective point $R=(X:Y:Z)$ on $E$ reduces to the identity at $p$ and to an affine point at $q$. Then $\gcd(Z,N)=p$.

*Proof.* On a nonsingular projective Weierstrass curve over a field, the unique point with $Z=0$ is the identity. Thus $Z\equiv0\pmod p$ and $Z\not\equiv0\pmod q$. Since $N=pq$ is squarefree, its gcd with $Z$ is exactly $p$. Scaling coordinates by a unit preserves these two conditions. $\square$

An affine addition or doubling routine encounters the same separation as a denominator that is invertible at one prime but zero at the other. An attempted inversion of a residue $d$ can compute $\gcd(d,N)$. A value strictly between 1 and $N$ is a factor certificate. If the gcd is $N$, the operation has failed at both primes and that particular test has not separated them.

ECM seeks scalar multiples that become the identity at one hidden prime before, or without, doing so at another. For a bound $B$, a standard first-stage scalar is
$$
M(B)=\operatorname{lcm}(1,2,\ldots,B)
=\prod_{\substack{r\le B\\ r\text{ prime}}}r^{\lfloor\log_r B\rfloor}.
$$
The exact condition is that the local point order divide this scalar. Having the entire local group order divide it is sufficient, but stronger than necessary. Merely saying that the order is $B$-smooth can omit an exponent condition: an order divisible by a power $r^e>B$ need not divide $M(B)$ even when every prime divisor is at most $B$. For instance, 8 is 3-smooth while it does not divide $M(3)=6$.

Lenstra's method varies the curve to vary the local group order, increasing the chances that a manageable scalar annihilates a point at one prime. It performs arithmetic modulo the composite integer and extracts nontrivial gcds; it does not first need the exact orders of the hidden local groups [3,4]. Point counts can explain a successful small example after the fact without being inputs to the factoring procedure.

The CRT point-count identity alone establishes neither an efficient public point-count algorithm nor an unconditional equivalence between the count of one arbitrarily supplied curve and factoring. Given the factors, one can work over the known prime fields and use Schoof's deterministic polynomial-time point-count algorithm [5]. A converse requires a precisely stated oracle, curve family, promises, and reduction; no such unrestricted converse is claimed here.

# A complete arithmetic example on 91

Take the public inputs
$$
N=91,\qquad E:y^2=x^3+2x+1,\qquad P=(0,1).
$$
The point lies on the curve because $1=0+0+1$. Its discriminant is $-944$, and $\gcd(-944,91)=1$, so the curve has good reduction at both prime divisors. Starting from these public inputs, repeated affine doubling uses
$$
\lambda=(3x^2+2)(2y)^{-1},\qquad
x'=\lambda^2-2x,\qquad y'=\lambda(x-x')-y
$$
whenever the denominator is invertible modulo 91.

The exact computation is:

| Attempt | Input point | Denominator modulo 91 | Gcd with 91 | Result |
|:---|:---|---:|---:|:---|
| $2P$ | $(0,1)$ | 2 | 1 | $(1,89)$ |
| $4P$ | $(1,89)$ | 87 | 1 | $(28,13)$ |
| $8P$ | $(28,13)$ | 26 | 13 | Factor 13 |

For the first doubling, $2^{-1}\equiv46\pmod{91}$, so the slope is $2\cdot46\equiv1$, giving $(1,-2)=(1,89)$. For the second, $87^{-1}\equiv68$, the slope is $5\cdot68\equiv67$, and the resulting point is $(28,13)$. The next denominator is $2\cdot13=26$, whose gcd with 91 is 13. Exact division returns the companion factor 7, and $7\cdot13=91$ verifies the factorization.

After the factor has been found, exhaustive small-field counts explain the event:
$$
\#E(\mathbb F_7)=5,\quad
\operatorname{ord}(P\bmod7)=5,\qquad
\#E(\mathbb F_{13})=8,\quad
\operatorname{ord}(P\bmod13)=8.
$$
Consequently, $8P$ is the identity modulo 13 and is $(1,2)$ modulo 7. The inability to represent that mixed point in the affine chart is exactly the useful failed inversion. The full projective group modulo 91 has $5\cdot8=40$ points. Its affine chart has $4\cdot7=28$ points, and adjoining only one identity would give 29 and miss 11 mixed points.

The scalar 8 and curve were selected to give a short transparent illustration. This is not a measured generic ECM search, and it does not claim that one particular standard first-stage bound separates these local orders at its final scalar. It demonstrates the factor-extraction mechanism with all arithmetic visible and with the local counts used only for explanation and verification.

# Fresh verification and measured resources

## What was checked

The companion verifier uses exact integer arithmetic and the following specified primitive roots. For each prime it checks every ordered pair of nonzero residues, and for each pair every divisor $d\mid\ell-1$, including $d=1$. It checks both the index congruence and the corresponding exact finite-field character identity.

| $\ell$ | $g$ | Unit pairs | Character cases, including order 1 |
|---:|---:|---:|---:|
| 7 | 3 | 36 | 144 |
| 11 | 2 | 100 | 400 |
| 13 | 2 | 144 | 864 |
| 31 | 3 | 900 | 7,200 |
| 101 | 2 | 10,000 | 90,000 |
| **Total** | | **11,180** | **98,608** |

There are 87,428 nontrivial-order cases. These are finite exact checks of implementations of the proved identities, not evidence that a finite sample proves a universal theorem.

A separate cohort contains 3,000 distinct products of two distinct primes, with 600 assigned to each modulus. It uses the first 3,000 lexicographic prime pairs in the declared interval $[103,4093]$, partitioned consecutively into five blocks. Actual products in this cohort range from 11,021 to 519,811 and use at most 19 bits. The primes exceed all five moduli, so no cohort input is a nonunit at its assigned modulus. This is a new deterministic run; the source material's earlier unprovided run is not asserted to have been reproduced.

The verifier also checks the exact modulo-31 fiber, the counterexamples above, the elliptic-curve witness, and general unit fibers for every modulus $2\le m\le200$. The latter includes 199 moduli, 12,231 unit product buckets, and 1,160,877 ordered pairs. Of those moduli, 153 are composite; their buckets account for 604,220 ordered pairs.

## Timing, hardware, and memory

The recorded run used CPython 3.12.14 on Linux x86_64, with an Intel Xeon Platinum 8573C reported by the host and one worker used. These are host-reported attributes, not a guarantee of dedicated cores or unrestricted machine resources. Wall time was measured with `time.perf_counter` in one run.

| Workload | Recorded wall time |
|:---|---:|
| Build and validate five supplied-root tables | 0.031 ms |
| Reduce 3,000 inputs modulo assigned moduli | 1.579 ms |
| Perform 3,000 index lookups | 0.066 ms |
| Check cohort outputs against known factors | 0.503 ms |
| Exhaustive prime-modulus identity checks | 42.582 ms |
| General-modulus product-fiber checks | 332.711 ms |
| Complete run before receipt serialization | 409.833 ms |

The lookup measurement includes Python iteration and allocation of the output list. The reduction cost is reported separately. The numbers are single-run measurements on tiny inputs and should not be treated as statistically stable microbenchmarks, estimates for RSA-sized factoring, or independent measurements of an ideal machine instruction.

The serialized index file occupies 1,997 bytes. Its reachable Python objects occupy 4,664 bytes under the program's explicit recursive accounting. The cohort CSV occupies 62,520 bytes. A separate traced table-build and query pass peaked at 203,840 bytes of traced allocations. Peak process RSS for the complete verifier was 15,204,352 bytes. These quantities measure different boundaries: packed asymptotic index bits, Python object sizes, serialized file bytes, traced allocations, and process RSS should not be substituted for one another.

The JSON receipt records finer timings, filenames, byte counts, and SHA-256 digests. Its executable source, index tables, and cohort are published alongside the paper. The numbers above describe that saved run; a rerun may have different timing or memory values while producing identical mathematical counts and data.

# A corrected statement for the function atlas

The publication-ready unification is the following.

**Finite modular character principle.** Fix a finite collection of moduli and the necessary cyclic-coordinate choices for their unit groups. The public product residues determine the corresponding product indices. Every multiplicative complex character of those unit groups is an exponential of a linear form in those indices. The full character family is equivalent, as mathematical information, to the original unit residues. For a unit residue modulo $m$, the unrestricted ordered factor-residue fiber has exactly $\varphi(m)$ elements.

Every part of this statement has been proved above. Its scope is narrower than a classification of all efficient arithmetic functions, and that precision makes it useful. The atlas can collapse genuinely redundant modular descriptions while retaining their different evaluation costs and representations. It can then ask a separate, concrete question: what additional operation or constraint identifies a true factor or improves a measured search?

The main corrections to a broader informal formulation are:

| Informal claim | Precise replacement |
|:---|:---|
| One scalar logarithm works for all moduli. | Prime moduli are cyclic; arbitrary unit groups require chosen cyclic coordinates, sometimes a vector. |
| A semiprime is an element of all profinite units. | Its full residue image is in $\widehat{\mathbb Z}$; restrict to moduli coprime to it for unit data. |
| Every cheap observation is one character. | The theorem classifies homomorphisms of the chosen finite group; efficient noncharacters exist. |
| All Lucas information is a parity of an index. | Quadratic discriminant signs are characters; the complete recurrence carries additional structure. |
| The modulo-31 sum has 29 ordered decompositions. | It has 30 unrestricted ordered pairs, 28 with unequal coordinates, or 16 unordered pairs. |
| Elliptic curves supply a nonabelian next step. | Elliptic-curve point groups are abelian; CRT and mixed local annihilation explain ECM. |
| One arbitrary point count is automatically equivalent to factoring. | The CRT identity is exact; a converse computational reduction needs explicit hypotheses. |

This framework leaves the factoring question open in the right place: obtaining and exploiting information that selects the true integer factors at a fully disclosed cost. A proven local identity, a finite experiment, a supplied private measurement, and an end-to-end factoring algorithm remain separate accomplishments.

# Reproduction and references

From the repository root, run:

```sh
python3 problems/rsa/code/index-map/verify.py
```

The program's README describes its output option and storage boundaries. The saved evidence is in `problems/rsa/artifacts/index-map/`. The source PDF and LaTeX are in `problems/rsa/papers/index-map/`. The proofs in this paper are written mathematical proofs; this edition does not claim a new Lean formalization.

The content is an exposition of established finite group, residue, and elliptic-curve facts, accompanied by independently written proofs and a fresh finite verifier. It does not claim discovery of multiplicative characters or ECM. The following primary or author-maintained sources establish the classical context.

1. Andrew V. Sutherland, **Dirichlet L-functions, primes in arithmetic progressions**, MIT 18.785, Lecture 18, Fall 2021. Sections on Dirichlet characters and characters of finite abelian groups. [Lecture notes](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf).

2. Andrew V. Sutherland, **The idele group, profinite groups, infinite Galois theory**, MIT 18.785, Lecture 26, Fall 2018. Inverse limits and profinite groups. [Lecture notes](https://math.mit.edu/classes/18.785/2018fa/LectureNotes26.pdf).

3. H. W. Lenstra, Jr., **Factoring integers with elliptic curves**, *Annals of Mathematics* 126 (1987), 649--673. DOI: [10.2307/1971363](https://doi.org/10.2307/1971363). [Publisher page](https://annals.math.princeton.edu/1987/126-3/p09).

4. H. W. Lenstra, Jr., **Elliptic curves and number-theoretic algorithms**, author manuscript, version July 16, 1986. [Author-hosted manuscript](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1986d/art.pdf).


5. René Schoof, **Elliptic curves over finite fields and the computation of square roots mod $p$**, *Mathematics of Computation* 44 (1985), 483--494. DOI: [10.1090/S0025-5718-1985-0777280-6](https://doi.org/10.1090/S0025-5718-1985-0777280-6). [Original paper](https://pages.cs.wisc.edu/~cs812-1/Schoof85.pdf).
