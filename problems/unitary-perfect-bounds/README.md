# Unitary perfect numbers and Erdős problem 1052

Dom the Developer

**Twelve-prime classification.** Wall’s number, 146361946186458562560000, is the unique unitary perfect number with exactly twelve distinct prime factors. The proof first excludes all exponents of 2 at least 768, reduces the 758 remaining exponents to 18, and exhausts the odd components at that exponent. The Python verifier checks the classification. Lean checks the residual inequalities and the displayed product identity.

[Paper (PDF)](classification/paper.pdf) · [TeX source](classification/paper.tex) · [Verifier and reproduction](classification/README.md) · [Lean lemmas](classification/ResidualGap.lean)

**Theorem 1.** A unitary perfect number coprime to 3 has at least 606 distinct odd prime factors. Its exponent of 2 is at least 606, and it exceeds $10^{2295}$.

**Theorem 2.** Among unitary perfect numbers with exactly twelve distinct prime factors and exponent of 2 congruent to 18 modulo 36, the only one is Wall's number, 146361946186458562560000. The congruence class has no upper cutoff.

These are computer-assisted proofs. The included Python programs check their numerical certificates. The Lean file checks the general component inequalities and the final two-component identity.

## The divisor equation

A unitary divisor takes either the whole power of each prime or none of it. Hence, for prime-power components $x_i$, unitary perfection means $\prod_i(x_i+1)=2\prod_i x_i$. Such a number is even. For an odd number with at least two prime factors the left side is divisible by four and the right side is not. A single odd prime power cannot satisfy the identity, and 1 fails as well. Write the even component as $2^a$. If there are $r$ odd components, taking valuations gives $a+1=\sum_i v_2(x_i+1)\ge r$, summing over the odd components.

## Proof of Theorem 1

Suppose 3 does not divide the number. Neither an odd component nor its successor is divisible by 3. Every odd component is therefore 1 modulo 6. Also $2^a+1$ is coprime to 3, so $a$ is positive and even. For $r\le40$, the ordered odd components satisfy $x_i\ge6i+1$ for $1\le i\le r$. The certificate checks the following strict inequality for each of those 41 choices.

$$
(1+2^{-\max(2,r-1)})\prod_{i=1}^r(1+1/(6i+1))<2.
$$

It follows that $a\ge40$. For the exponent at 5, consider 0, 2, or at least 4. For 7, consider 0, 1, 2, or at least 3. For 13, consider 0, 1, or at least 2. In these 36 rows, an exact exponent $e$ at prime $j$ permits at most $e$ other components with $j\mid x+1$, by the divisor equation. For each open-ended exponent case retain only the lower bound on its own component.

Set $L=16000$. For each odd prime base other than 3, 5, 7 and 13, list its powers $x\le L$ that are 1 modulo 3. Label a power by the first exact-budget prime dividing $x+1$, in the order 5, 7, 13, or label it zero if there is none. For each base retain its smallest power at each label. Keep all zero-label entries. At each nonzero label $j$, keep the $e_j$ smallest entries across all bases, or all if fewer exist. Add one entry $j^{e_j}$ for each present selected prime, using its minimum exponent in an open-ended row. Add 605 artificial entries $L+1$.

If there are at most 605 odd components, the resulting sorted entries bound the sorted component values from below, coordinate by coordinate. To see this, charge each real component at most $L$ to its base and label. Each base occurs once. The number charged to each nonzero label cannot exceed its budget. Replacing these charged values by the smallest available entries only decreases them. The artificial entries cover all larger powers and all larger primes. Allowing the same comparison base in different labels only enlarges the upper bound. Thus the product of $1+1/z$ over the 605 smallest entries bounds the entire odd contribution, including when fewer components occur.

Multiplying by $1+2^{-40}$ gives an upper bound strictly below 2 in all 36 rows. The largest, rounded upwards, is 1.999992157, in the row $v_5\ge4,\ v_7=1,\ v_{13}=1$. This contradicts the divisor equation. Now $r\ge606$ implies $a\ge605$, and evenness gives $a\ge606$. Each allowed base $p>3$ contributes at least $p$ if $p\equiv1\pmod3$, or $p^2$ otherwise. The 606 smallest such minima, multiplied by $2^{606}$, exceed $10^{2295}$. Their largest is 9721. The certificate uses exact integers throughout.

## Proof of Theorem 2

For $a\equiv18\pmod{36}$, the number $2^{18}+1=5\cdot13\cdot37\cdot109$ divides $2^a+1$ because $a/18$ is odd. Thus those four primes divide the number. Theorem 1 forces 3 to divide it as well.

Search the eleven odd components in increasing order. After a prefix, write the remaining ratio as $A/B$ in lowest terms, initially $2/1$. Choosing $x$ changes it to $Ax/[B(x+1)]$. A residual ratio at most 1 cannot be completed. Let $s$ be the number of odd components still needed and $t$ the sum of $v_2(x+1)$ in the prefix.

1. We have $a\ge t+s-1$. Since at least one odd component remains, $1+2^{-a}<A/B$. Choose the least exponent $f$ consistent with both restrictions, $a\ge18$, and the prescribed progression. Put $E=2^f$. The valuation sum forces one of the remaining components to be at least $2^{\lceil(f+1-t)/s\rceil}-1$.
2. Every odd prime power dividing $B$ forces a remaining component of that base with at least that exponent. A forced base already used is impossible. Each of 3, 5, 13, 37 and 109 that is still missing must occupy a slot. For a previously used odd prime $p$, the valuation of any later $x+1$ at $p$ is at most $v_p(A)$. All these claims follow by cross multiplication.
3. If the next odd component is $x$, the increasing components beginning there contribute at most $(x+s)/x$, by telescoping at consecutive integers. Consequently
$$
x\le\left\lfloor\frac{sB(E+1)}{AE-B(E+1)}\right\rfloor.
$$
With more than one component left, $x>B/(A-B)$. For a trial lower bound, assign each forced base its least allowed power and fill the free slots with successive possible odd integers. Relaxing some primality and congruence tests only decreases the comparison entries. Raise the largest lower bound if needed to meet step 1. If their combined ratio times $1+1/E$ is below $A/B$, all completions above the trial lower bound are excluded. This justifies narrowing the finite interval. If all slots have forced bases, only powers of those bases require enumeration.
4. With a single odd component $x$ remaining, let $K=A-B$. We have
$$
(Kx-B)(K2^a-B)=AB.
$$
Both factors are positive integers, so $K2^a\le AB+B$ and $x=B(2^a+1)/(K2^a-B)$. Test all powers of two in the progression up to this derived bound using integer division and a prime-power test.

The exhaustive search returns $2^{18}$ with odd components $3,7,11,13,19,37,79,109,157,313,625$. Their product and divisor sum verify the result directly. A second run without assuming 3 occurs returned the same tuple after 1,197,173 recursive states.

## Reproduction

Run the file three_free.py with Python 3.10 or newer. Run twelve.py with SymPy installed. Every factorization used by the twelve-component search is checked by multiplying its factors back and testing their primality below $2^{64}$, the deterministic range of SymPy's primality test. Use ordinary Python with assertions enabled. The classification linked above extends Theorem 2 to every exponent. Finiteness over all component counts remains open.

Frei's earlier three-free bound, as recorded by OEIS, gives 144 distinct odd prime factors and $n>10^{440}$. Wall identified the twelve-component example. No priority claim is made over all earlier work.

- [Erdős problem 1052](https://www.erdosproblems.com/1052)
- [OEIS A002827 and references](https://oeis.org/A002827)
- [C. R. Wall, The Fifth Unitary Perfect Number](https://doi.org/10.4153/CMB-1975-021-9)
