# Residue crossings, character ambiguity, and factor witnesses

Formalization for **@domthedeveloper**, November 30, 2026.

**Verified:** 60 theorems in ten modules; 70 total declarations audited. The combined build and axiom audit passed under Lean 4.35.0 and the pinned mathlib revision. [Build output](receipts/build.txt) · [Axiom audit](receipts/axioms.txt) · [Machine-readable receipt](receipts/verification.json) · [Declaration index](THEOREMS.tsv).

This project turns the RSA crossing catalogue into exact theorems about observations, multiplicative characters, Lucas recurrences, CRT solution sets, and sum-of-two-squares information. Its central distinction is between an algebraic identity, an algorithm that evaluates it, a decision procedure, and an algorithm that returns a witness or factor.

It accompanies the [residue-crossings paper](../../../papers/residue-crossings/) and the [atlas solver](../../../code/atlas-maps/#residue-crossings). The proofs certify the stated arithmetic; they do not assert that the Python implementation has been extracted from Lean.

The foundational mathematics is classical. The new deliverable is this integrated Lean development and its explicit hypotheses and claim map. It does not assert a universal computational boundary between quadratic symbols and finer information, or a new factoring algorithm.

## Build

The project pins **Lean 4.35.0** and **mathlib v4.35.0**, with exact dependency revisions in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Crossings.lean` imports every module. `Audit.lean` prints the axioms used by every theorem and by the equivalence constructions. `python3 verify.py` regenerates the declaration index, performs both checks, and writes source hashes and validation timings to `receipts/verification.json`. The delivered verification receipt records the actual compiler result. No proof uses `sorry`, `admit`, a project-specific axiom, or `native_decide`.

## 1. The exact observation theorem

Let `obs : X → Y` be a specified observation and `target : X → Z` a desired quantity. With a nonempty output type, a decoder exists exactly when the target is constant on every observation fiber:

\[
\exists D,\ \forall x,\ D(\operatorname{obs}(x))=\operatorname{target}(x)
\iff
\forall x,x',\ \operatorname{obs}(x)=\operatorname{obs}(x')
\Rightarrow\operatorname{target}(x)=\operatorname{target}(x').
\]

**Proof.** A decoder gives the implication by substitution. Conversely, choose a representative in each inhabited fiber and return its target value; fiber constancy makes this well-defined. Use a default value outside the image. This is the classical factor-through criterion, already represented in mathlib by `Function.factorsThrough_iff`.

One collision with different target values therefore rules out *every* decoder from that observation, regardless of computation time. Postprocessing cannot separate an existing collision.

The qualifier “that observation” is essential. On canonically ordered distinct prime pairs, the entire product is injective by unique factorization. A factor is consequently a set-theoretic function of the full integer N. The theorem proves no bound on the cost of evaluating that function.

Formal statements: [Observation.lean](Crossings/Observation.lean), especially `decoder_iff_fiber_constant`, `collision_obstructs_decoder`, `ordered_prime_product_injective`, and `smaller_factor_has_set_theoretic_decoder`.

## 2. Exactly how much a local product leaves undetermined

For a commutative group G and a fixed n in G, the set

\[
\{(x,y)\in G^2:xy=n\}
\]

is in bijection with G through

\[
x\longmapsto(x,x^{-1}n).
\]

Consequently a known unit residue n modulo m leaves exactly phi(m) compatible **ordered pairs of unit residues**. This count concerns the relaxed local congruence equation. It is not a count of actual prime factorizations of the full integer N, or of pairs satisfying an additional size restriction.

There is also a precise symmetry description:

\[
xy=x'y'\iff\exists u,\ x'=ux,\quad y'=u^{-1}y.
\]

A feature of the residue pair depends only on its product exactly when all these twists preserve it. This gives a rigorous test for whether a proposed target can be recovered from a chosen product observation.

Formal statements: [ProductFibers.lean](Crossings/ProductFibers.lean), including `productFiberEquiv`, `unit_residue_product_fiber_card`, and `product_fiber_constant_iff_twist_invariant`.

## 3. Residues and characters

For every positive modulus m,

\[
(pq)\bmod m=((p\bmod m)(q\bmod m))\bmod m.
\]

No primality assumption on m is needed. For positive odd prime denominators p and q and any integer a, including negative and composite a,

\[
J(a,pq)=J(a,p)J(a,q).
\]

The Lean statement of denominator multiplicativity is more general and matches mathlib's definition. For odd positive N, Jacobi and Kronecker symbols agree. Thus the signed/composite numerator examples in the crossing catalogue are covered without a separate empirical sweep.

The supplementary laws read only N modulo 4 or 8:

\[
J(-1,N)=(-1)^{(N-1)/2},\qquad
J(2,N)=(-1)^{(N^2-1)/8}.
\]

When both local symbols are nonzero, product +1 allows exactly the sign pairs (+1,+1) and (-1,-1); product -1 allows (+1,-1) and (-1,+1). This is an exact statement about a particular two-sign observation, not a universal factoring lower bound.

Formal statements: [Characters.lean](Crossings/Characters.lean).

### A concrete nonquadratic counterexample

Let c(a) be a squared modulo 7, viewed in the field Z/7Z. Then

\[
c(pq)=c(p)c(q),\qquad c(a)^3=1\quad(7\nmid a).
\]

Its table is

| a modulo 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| c(a) | 0 | 1 | 4 | 2 | 2 | 4 | 1 |

Since c(3)=2 and 2 squared is 4, not 1, this character has order three. Identifying 2 with a complex cube root of unity gives the usual cubic Dirichlet character. Its evaluation requires reduction modulo 7 and a fixed amount of small arithmetic. The assertions “only quadratic characters are cheap” and “every higher character requires factoring” are false.

Formal statements: [CubicCharacter.lean](Crossings/CubicCharacter.lean). More substantial efficient cubic and quartic Jacobi-symbol algorithms appear in the prior work below; those algorithms themselves are not reimplemented here.

## 4. Lucas recurrences and CRT

Define V_0=2, V_1=P, and V_(n+2)=P V_(n+1)-Q V_n. Every ring homomorphism f preserves this recurrence:

\[
f(V_n(P,Q))=V_n(f(P),f(Q)).
\]

The proof is induction on the consecutive-term state. Applying it to the CRT ring equivalence for coprime moduli gives the exact pair of local recurrence values.

CRT also gives a bijection of k-th-power solution sets, so their cardinalities multiply:

\[
\#\{x\bmod mn:x^k=a\}
=\#\{x\bmod m:x^k=a_m\}\,
\#\{x\bmod n:x^k=a_n\}.
\]

The cardinality theorem does not make either count cheap. Likewise an efficiently evaluated recurrence is not an efficiently computed period, entry point, or group order.

For Fibonacci, the classical sign relation says that the rank of appearance z(p) divides p-(5/p), rather than determining z(p). General Lucas sequences use their discriminant P²-4Q and the sequence values, not universally the single symbol (5/N).

For elliptic curves, Schoof's polynomial-time point-counting theorem is over a specified finite field. It does not automatically provide point counts over an unknown composite CRT ring. No such point-counting algorithm, or general elliptic-curve formalization, is asserted in this project.

### A complete easy cubic-decision family

If distinct primes p and q are both 2 modulo 3, every residue modulo pq is a cube. For a prime p in this class, an explicit cube root of a is

\[
a^{(2p-1)/3}\pmod p.
\]

Fermat's theorem proves the formula, and CRT combines the two roots. This is a theorem under the **factor-class promise**. The public condition N=1 modulo 3 alone does not certify that promise. The proof does not produce an unknown-factor cube-root algorithm from N alone.

Formal statements: [CRT.lean](Crossings/CRT.lean), particularly `map_lucasV`, `lucasV_crt_components`, `crtPowerRootsEquiv`, `crt_power_root_count`, `cube_root_prime_two_mod_three`, and `every_residue_cube`.

## 5. Sum of two squares reads a specific quadratic decision

For distinct odd primes p,q,

\[
N=pq=a^2+b^2\text{ for some integers }a,b
\iff p\equiv q\equiv1\pmod4
\iff -1\text{ is a square modulo }N.
\]

The middle equivalence follows from the classical criterion that every prime 3 modulo 4 must have even valuation in a sum of two squares. Each prime occurs once here. Conversely, primes 1 modulo 4 are sums of two squares, and the Brahmagupta identity preserves representability under products. The square-root characterization follows from the prime criterion and CRT.

The Lean definition uses natural-number squares; `sum_two_squares_iff_integer` formally proves that this has exactly the same existential meaning as integer squares, using absolute values. Distinctness is essential: 9=3²+0² is representable even though its only prime factor is 3 modulo 4.

Knowing the factorization decides this property. It does **not** follow that a decision oracle factors N. A divisor-sum formula is one description of a function, not a proof that every evaluation method must list the divisors. Finding a representation, finding roots, counting representations, and deciding existence are separate tasks.

Formal statements: [SumSquares.lean](Crossings/SumSquares.lean), including `semiprime_sum_two_squares_iff` and `semiprime_sum_two_squares_iff_neg_one_square`. The classical exact integer representation-count formula r_2(n)=4 sum_(d|n) chi_4(d) is cited background, not a theorem newly formalized here.

### The factor-sum bit used by the atlas

Write S=p+q. For any odd natural numbers p,q, primality is unnecessary for

\[
S\equiv N+1\pmod4,\qquad
S\equiv N+1+4\,[p\equiv q\equiv3\pmod4]\pmod8.
\]

The bracket is 1 when its condition holds and 0 otherwise. The identity N+1-S=(p-1)(q-1) proves the formulas: both factors on the right are even, and their product is 4 modulo 8 precisely when each is 2 modulo 4. Since +4 and -4 agree modulo 8, the result matches the paper's subtraction formula.

For distinct odd primes with N=1 modulo 4, the two possibilities become

| Two-squares decision | Factor residues modulo 4 | S modulo 8 |
| --- | --- | --- |
| Yes | 1, 1 | (N+1) modulo 8 |
| No | 3, 3 | (N-3) modulo 8 |

Thus this decision bit is exactly equivalent, arithmetically under the promise, to selecting which of these two residues is the factor sum. This is useful partial factor information; its equivalence to one low sum bit is not an equivalence to complete factoring. The mod-four sum is already accessible from N alone.

All five statements, including both directions of the two mod-eight equivalences, are formalized in [FactorSum.lean](Crossings/FactorSum.lean). This connects the Lean project directly to the companion paper's main proposition and the solver's `possible_sum_mod_8` field.

## 6. A genuine impossibility theorem for fixed residue observations

For every fixed positive modulus m and every cutoff B, there exist distinct-prime semiprimes N_+=pq and N_-=rs with all four primes exceeding B such that

\[
N_+\equiv N_-\pmod m,
\quad p\equiv q\equiv1\pmod4,
\quad r\equiv s\equiv3\pmod4.
\]

Exactly N_+ is a sum of two squares.

**Proof.** Dirichlet's theorem supplies arbitrarily large distinct primes p,q in the class +1 modulo 4m, and r,s in the class -1 modulo 4m. Both products are 1 modulo 4m, hence equal modulo m. The two-squares theorem separates them. The case m=1 is included; the common product residue is then 0 under the conventional least-residue notation.

No function of N modulo one fixed m can therefore classify this property for every distinct odd semiprime. The statement rules out arbitrary decoders, including unbounded precomputation of a table indexed only by that fixed residue. A fixed finite list of positive moduli has a positive common multiple, so the same obstruction applies to any fixed finite residue vector and any postprocessing of it.

For a small example,

\[
65=5\cdot13=1^2+8^2,\qquad321=3\cdot107,
\qquad65\equiv321\pmod{128}.
\]

The second number is not a sum of two squares. This finite example and the universal theorem are both checked by Lean.

The conclusion does not cover moduli that grow or are selected adaptively with N, a bounded finite input range, or algorithms that use additional information from N. Taking m>N preserves the entire input as its residue, which explains why the unqualified sentence “no residue can distinguish them” is false.

Formal statements: [ResidueCollision.lean](Crossings/ResidueCollision.lean) and [ResidueFamilies.lean](Crossings/ResidueFamilies.lean), including `fixed_modulus_semiprime_collision`, `no_fixed_modulus_classifier`, and `no_finite_residue_classifier`.

### Stronger theorem: every admissible unit class

The residue-1 result strengthens to every class a satisfying

\[
\gcd(a,m)=1,\qquad a\equiv1\pmod{\gcd(m,4)}.
\]

For every cutoff, that class contains semiprimes of both kinds with all prime factors above the cutoff. Generalized CRT gives t congruent to a modulo m and to 1 modulo 4. This t is coprime to 4m. Apply Dirichlet to the unit classes 1, t, -1, and -t modulo 4m, pairing the first two and last two. Both products reduce to a modulo m, with factor classes (1,1) and (3,3) modulo 4.

For odd m the compatibility condition is automatic. For m equal to 2 modulo 4 it follows from coprimality. For a multiple of 4 it is exactly a=1 modulo 4. The Lean theorem uses natural-number representatives a; negative integer classes are covered by choosing their least nonnegative representatives.

Formal statements: `admissible_class_lift` and `admissible_class_semiprime_collision` in [AdmissibleClasses.lean](Crossings/AdmissibleClasses.lean). This proves the full admissible-class statement from the companion paper.

## 7. The factor-extraction bridge

If N=pq, q is prime, p divides w and q does not divide w, then

\[
\gcd(N,w)=p.
\]

This is the precise bridge from a **split divisibility witness** to a factor. Computing a modular expression can be cheap while finding parameters that produce a split witness is difficult. Pollard's methods and Lenstra's elliptic-curve method exploit this distinction. The theorem identifies exactly what a candidate crossing must deliver; it does not assume a fast way of finding that crossing.

Formal statement: `gcd_of_split_witness` in [CRT.lean](Crossings/CRT.lean).

## 8. Computational costs and what the Lean proofs certify

Use the classical bit model, b=bitlength(N), multiplication cost M(b), and h=bitlength(k) for a recurrence index. Bounds below are theoretical upper bounds, not benchmarks or formally verified time analyses. Moduli and numerators in the first two variable-size rows have O(b) bits. Fixed small residue tables are part of the algorithm description.

| Operation | Build/setup | Online upper bound | Persistent index | Verification |
| --- | --- | --- | --- | --- |
| N modulo a fixed small m; fixed cubic character modulo 7 | None beyond constant table | O(b) by reading the input bits | O(1) | Re-evaluate in O(b) |
| N modulo an O(b)-bit m | None | O(b²) using ordinary long division | None | Re-evaluate in O(b²) |
| Jacobi symbol with O(b)-bit inputs | None | O(b²) using a binary Jacobi algorithm | None | Re-evaluate; a supplied factorization also checks local products |
| V_k modulo N by binary 2-by-2 matrix powering | None | O(M(b) h) arithmetic bit cost | None | Re-evaluate with the same bound |
| gcd(N,w), with O(b)-bit w | None | O(b²) using ordinary Euclid | None | Divide N by the returned candidate and check the product |
| Sum-of-two-squares decision from supplied prime factors | Factorization supplied externally | O(b) for this distinct-semiprime residue criterion | None | Check the factor product, primality, and residues separately |
| Dirichlet collision construction | No efficient search bound claimed | Existence theorem | None | Four primality checks, residues, and the proved criterion |

The modular arithmetic procedures use O(b) working bits at these elementary bounds, excluding the h-bit index and storage of any input/output transcript. The supplied-factor row explicitly excludes the cost of obtaining or certifying the factorization. None of the existence and cardinality proofs is sold as an efficient executable search. Lean build times are validation costs, not the runtimes of these number-theoretic algorithms.

The Lean definition `lucasPair` specifies the recurrence with k successive steps. The logarithmic-index bound in the table refers to the separate standard binary-matrix evaluation algorithm, assuming P and Q are already reduced modulo N; that optimized evaluator and its runtime are not implemented or verified here.

In the atlas cost notation C=(T_build,T_setup,T_online,T_verify,S_index,S_peak), fixed small residues have the upper-bound record (O(1),0,O(b),O(b),O(1),O(b)); ordinary Jacobi evaluation has (0,0,O(b²),O(b²),0,O(b)); binary-matrix Lucas evaluation has (0,0,O(M(b)h),O(M(b)h),0,O(b+h)). These are estimates from the specified algorithms, not timing measurements. A fixed residue lookup cannot overcome the collision theorem, regardless of T_build or S_index, because its indexing observation identifies the two opposite examples.

## 9. Prior work and novelty

The closest conceptual predecessor found is **Terence Tao's December 29, 2009 answer** on counting prime factors. He discusses extracting a useful bit, varying number fields or Dirichlet twists, using Gaussian splitting to distinguish factor classes modulo 4, and collecting enough congruences for CRT. He describes a folklore expectation and gives a parity-related qualification. It is not a universal proved reduction.

The aggregate sign versus local residuosity distinction is already central to **Goldwasser and Micali's 1984 probabilistic encryption**. The particular decision problem “is N a sum of two squares?” was explicitly asked by **Harald Helfgott in 2011**; Peter Shor's comment distinguishes testing -1 from arbitrary quadratic residuosity. **Rybalov (2020)** studies the decision problem's generic complexity with explicit assumptions. These sources do not establish the blanket reverse reduction claimed in the original crossing discussion.

**Damgård and Frandsen (2003/2005)** and **Bach and Sandlund (2018)** give efficient algorithms for higher Jacobi/residue symbols in Eisenstein or Gaussian integer settings. Aggregate symbols must not be confused with full power-residuosity decision modulo an unknown RSA modulus.

### Sources

1. Terence Tao, [original answer on counting prime factors](https://mathoverflow.net/questions/3820/how-hard-is-it-to-compute-the-number-of-prime-factors-of-a-given-integer), December 29, 2009.
2. Harald Helfgott and respondents, [Testing whether an integer is the sum of two squares](https://mathoverflow.net/questions/57981/testing-whether-an-integer-is-the-sum-of-two-squares), March 2011. This is firsthand mathematical discussion, not a refereed reduction proof.
3. Shafi Goldwasser and Silvio Micali, [Probabilistic Encryption](https://mit6875.github.io/PAPERS/probabilistic_encryption.pdf), JCSS 28 (1984), 270–299.
4. A. N. Rybalov, [On generic complexity of the problem of representation of natural numbers by sum of two squares](https://www.mathnet.ru/eng/pdm707), Prikl. Diskr. Mat. 48 (2020), 93–99, DOI [10.17223/20710410/48/8](https://doi.org/10.17223/20710410/48/8).
5. Ivan B. Damgård and Gudmund Skovbjerg Frandsen, [Efficient Algorithms for gcd and Cubic Residuosity in the Ring of Eisenstein Integers](https://www.brics.dk/RS/03/8/index.html), BRICS RS-03-8 (2003), journal version 2005.
6. Eric Bach and Bryce Sandlund, [On Euclidean Methods for Cubic and Quartic Jacobi Symbols](https://arxiv.org/abs/1807.07719), 2018.
7. René Schoof, [Elliptic Curves Over Finite Fields and the Computation of Square Roots mod p](https://pages.cs.wisc.edu/~cs812-1/Schoof85.pdf), Mathematics of Computation 44 (1985), 483–494.
8. Hendrik W. Lenstra Jr., [Factoring integers with elliptic curves](https://annals.math.princeton.edu/1987/126-3/p09), Annals of Mathematics 126 (1987), 649–673.
9. Jiří Klaška, [Donald Dines Wall's Conjecture](https://www.fq.math.ca/Papers1/56-1/Klaska10917.pdf), Fibonacci Quarterly 56 (2018), 43–51; see the rank-of-appearance relation and its original references.
10. mathlib, [SumTwoSquares documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SumTwoSquares.html), and the pinned source revision in this project's manifest.

No claim of priority is made for the observation criterion, product-fiber bijection, character identities, CRT constructions, two-squares criterion, or the Dirichlet corollary. The rigorously delimited contribution is the integrated, reproducible formal catalogue and its correction of the overbroad boundary claim.
