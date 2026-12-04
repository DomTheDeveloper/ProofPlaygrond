# Deterministic preprocessing for the fifth-root generator

Let $N\ge 2$. The default parameters in `generator_preprocess.py` are $r=m=\lceil N^{1/5}\rceil$. The program checks even numbers and squares directly. Every successful branch returns the actual tested residue, a proper divisor equal to its gcd with $N$, and the complementary quotient.

## Screening the smaller divisor

Put $B=\max(\lfloor N^{1/3}\rfloor,\lceil\sqrt{N/r}\rceil)$. The multiplication-tree block sieve tests integers through at least $B$, or through the entire least-divisor range if that ends sooner. Its width is at most $\lceil\sqrt B\rceil$. A composite with three or more prime factors counted with multiplicity has a prime factor at most $\lfloor N^{1/3}\rfloor$. Thus, once the screen finishes without a factor or a prime certificate, any remaining composite is $pq$ with distinct primes $p<q$ and $p^2r\ge N$. This is the shape needed in Harvey's algorithm. The code computes the rational square root ceiling as $\lceil\sqrt{\lceil N/r\rceil}\rceil$.

## Producing a high-order base or finishing the search

Set $L=1$; maintain $L\mid(s-1)$ for every prime $s\mid N$. Stop refining as soon as $L\ge\lceil N^{1/10}\rceil$.

1. If $L$ is below the threshold, scan $x=2,\ldots,L+1$. A proper gcd with $N$ already splits the input. Otherwise choose the first unit with $x^L\not\equiv1\pmod N$. Such a choice exists: for any prime $s\mid N$, the invariant implies $s\ge L+1$. The $L+1$ integers from 1 through $L+1$ are distinct in the field modulo $s$. At most $L$ are roots of $X^L-1$, and 1 is a root. If the non-root found is a nonunit, its gcd splits $N$; all candidates in this loop are smaller than $N$.
2. Scan the first $m$ positive powers modulo $N$. If none is 1, $x$ is a certified unit of order greater than $m$. Otherwise the first identity gives the exact order $t\le m$. For every distinct prime divisor $e\mid t$, compute $g_e=\gcd(x^{t/e}-1,N)$. Since $t$ is the exact order modulo $N$, $g_e<N$. A value $g_e>1$ supplies a separating residue.
3. If every $g_e=1$, the local order of $x$ is exactly $t$ at every prime $s\mid N$. Indeed, any proper divisor of $t$ divides some $t/e$, contradicting $g_e=1$. Hence $t\mid(s-1)$ for every $s$. Replace $L$ by $\operatorname{lcm}(L,t)$. The choice of $x$ implies $t\nmid L$, so this update at least doubles $L$ and preserves the invariant.

Once $L$ reaches the threshold, all possible least prime divisors occur among $1+kL$, for $1\le k\le K=\lfloor(\lfloor\sqrt N\rfloor-1)/L\rfloor$. If $K=0$, $N$ is prime. Otherwise set $w=\lceil\sqrt K\rceil$ and compute the monic polynomial
$$
P(X)=\prod_{i=1}^{w}(X+1+iL).
$$
Evaluate it at $jwL$ for $0\le j<\lfloor K/w\rfloor$ using a monic product/remainder tree modulo $N$. Each evaluation multiplies exactly one full block of candidates. For one nonunit block, scan its at most $w$ individual terms to retrieve the actual witness. Check the final incomplete block directly. Because every tested integer is between 2 and $\lfloor\sqrt N\rfloor$, every nonunit yields a proper divisor, even when the block gcd is $N$. If all block values and final terms are units, this proves $N$ prime.

This is a specialization of the bounded-order refinement and congruence-restricted factor search in Hittmeir, Algorithm 6.2. The degree bound on $X^L-1$ and thresholds used here suffice for the smaller target order $m\asymp N^{1/5}$. Harvey's published deterministic outer algorithm uses Hittmeir's high-order subroutine with $D\asymp N^{2/5}$; the source bound for that exact algorithm includes sharper logarithmic factors.

## Cost and conclusion

Write $b=\lceil\log_2(N+1)\rceil$. With the default parameters, $B=O(N^{2/5})$, so the initial block sieve has width $O(N^{1/5})$. There are $O(b)$ refinement rounds. Each uses at most $O(N^{1/10})$ small candidate exponentiations, $m=O(N^{1/5})$ modular products, and trial division up to $\sqrt m$ to factor the known order. If the final progression stage runs, $K\le\sqrt N/L\le N^{2/5}$. Its width is $O(N^{1/5})$.

A certified base passes the hypotheses of Harvey's full Algorithm 4.2. The number of baby residues is $m$. The number of giant residues is
$$
O\!\left(r\log(2r)+\frac{\sqrt N\,\log(2r)}{m\sqrt r}\right)=O(N^{1/5}\log N).
$$
Sorting, modular powers, and multipoint evaluation using fast polynomial arithmetic contribute polynomial factors in $b$. The deterministic generator thus takes $N^{1/5}\operatorname{poly}(b)$ bit operations in the usual fast-arithmetic model. This asymptotic statement concerns the construction; timings of a particular Python/FLINT build are measurements. Full coverage requires the unrestricted giant-step range. For capped experiments, a miss does not prove primality.

## Sources

- David Harvey, *An exponent one-fifth algorithm for deterministic integer factorisation*, Lemma 3.3, Algorithm 4.2 and Proposition 4.2. <https://arxiv.org/abs/2010.05450>
- Markus Hittmeir, *A babystep-giantstep method for faster deterministic integer factorization*, Algorithm 6.2 and Theorem 6.3. <https://doi.org/10.1090/mcom/3313>
