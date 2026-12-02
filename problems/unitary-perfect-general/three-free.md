# Odd prime divisors of exponent one in the three-free case

Dom the Developer

**Theorem.** If a unitary perfect number $N$ is coprime to 3, at least 3,501 distinct odd primes divide $N$ to exponent exactly one. All these primes are 1 modulo 3. Moreover $2^{3500}$ divides $N$ and $N>10^{16336}$.

**The balance equation.** Write each component as a prime power $x$ with its full exponent in $N$. Then $\prod(x+1)=2\prod x$. Such a number is even. Indeed, two odd components would make the left side divisible by four if all components were odd, while a single odd component cannot satisfy the balance. Write the even component as $2^a$ and let $r$ count the odd components. Since $3\nmid N$, every component is 1 modulo 3, for otherwise its successor would be divisible by 3. In particular $a$ is even and positive, and any base congruent to 2 modulo 3 has even exponent. Moreover $a+1=\sum_{x\ {\rm odd}}v_2(x+1)\ge r$. The ordered odd components satisfy $x_j\ge6j+1$. For $0\le r\le40$, exact multiplication gives

$$
(1+2^{-\max(2,r-1)})\prod_{j=1}^r(1+1/(6j+1))<2.
$$

Thus $r\ge41$ and $a\ge40$.

**Separating first powers from higher powers.** For each odd prime $p>3$ initially allow the factor $1+p^{-2}$. It bounds the contribution when $p$ is absent or has exponent at least two. If $p$ has exponent one, upgrade this factor by $g(p)=p(p+1)/(p^2+1)$, which is decreasing for $p\ge3$. Only primes congruent to 1 modulo 3 qualify. The product of all baseline factors is bounded using the primes up to $L=120000$ and the rational estimate

$$
\prod_{p>L}(1+p^{-2})\ \le\ \prod_{m>L}\frac{m^2}{m^2-1}=\frac{L+1}{L}.
$$

Multiply the bound by $1+2^{-40}$ to include the even component.

**Accounting for the successors.** The verifier partitions possible exponents at up to 44 specified primes. Classes for a prime $q\equiv2\bmod3$ are $0,2,\ge4$. For other selected primes they are $0,1,\ge2$, with the finer split $0,1,2,\ge3$ at 7. For each selected base remove its initial baseline factor and insert its component ratio, using the minimum exponent in an open-ended class. An absent base contributes one. Whenever $v_q(N)=e$ is fixed, the successors of all components together have exactly $e$ factors of $q$, counted with multiplicity. Subtract the contributions from the successors of selected components whose exponents are fixed. A negative remainder excludes that branch.

Suppose at most 3,500 odd primes have exponent one. Remove the slots already assigned to selected bases of exponent one. Assign every other eligible prime $p\le L$ to the first fixed-budget prime dividing $p+1$, in the listed order, or leave it unrestricted if there is none. For a label with remaining budget $b$, at most $b$ candidate primes with that label can contribute their upgrade. Replacing those primes by the $b$ smallest in that label can only increase the product. Pool these lists and the unrestricted candidates, then select the largest available upgrades for the remaining slots. Pad with $g(L+1)$ if needed. Every genuine upgrade from a prime above $L$ is bounded by that padding. Thus a ceiling below two excludes the whole exponent class even when $N$ has arbitrarily many other prime factors.

**Certificate.** Run the file three_free_singletons.py with Python and assertions enabled. The standard-library verifier uses exact rational arithmetic and integer ceilings in units of $10^{-17}$. It visits 598 states and reaches 40 leaves excluded by valuation budgets and 360 leaves excluded by products. The largest ceiling among the latter is $199996526879081965/10^{17}<2$. All branching ranges over exhaustive exponent classes. A branch still undecided after the last class raises an error.

Finally $r\ge3501$ implies $a\ge3500$. Multiplying $2^{3500}$ by the 3,501 smallest primes congruent to 1 modulo 3 gives more than $10^{16336}$ by exact integer comparison. The largest prime in that product is 71143.
