# A balanced Farey cover with a shared baby table

Dom the Developer · 3 December 2026

Let $N=pq$ with $p<q$ odd primes. The balanced branch covers $1/2\le\rho=p/q\le1$. Its inputs are only $N$, a unit $x$ and two public integers $B\ge2$ and $m\ge1$. The complete driver chooses $B=\max(2,\lceil N^{1/10}\rceil)$, $m=\lceil N^{1/5}\rceil$, uses the verified order preprocessor, and falls back to the complete weighted search on a miss. The driver can therefore accept any integer $N\ge2$ without a balance promise.

## Constructing the cells

List every reduced $a/b$ in $[1/2,1]$ with $1\le b\le B$, in increasing order. For adjacent $a/b<c/d$ the Farey identities give $bc-ad=1$ and $b+d>B$. Place their shared boundary at the mediant $(a+c)/(b+d)$. Close the first and last cells at $1/2$ and $1$, respectively. The closed cells cover the entire interval, and their only overlaps are shared boundaries. Either adjacent center suffices at a boundary.

For a given weight $s=a/b$ define $f_s(t)=\sqrt N(a/\sqrt t+b\sqrt t)$. Its minimum is $2\sqrt{abN}$ at $t=s$. Its derivative has the sign of $bt-a$, so its maximum on this cell occurs at one of its two endpoints. At the true ratio $f_s(\rho)=aq+bp$ is an integer. Thus the exact inclusive candidate interval for the continuous cell image, intersected with the integers, is $[C,U]$, where

$$
C=\lceil\sqrt{4abN}\rceil,
\qquad
U=\max_{e/f\text{ an endpoint}}
\left\lfloor\sqrt{\frac{N(af+be)^2}{ef}}\right\rfloor .
$$

Both bounds are computable using integer arithmetic. Integer square root of the quotient's floor yields the exact upper endpoint. A cell with $U<C$ contains no candidate integer and is skipped.

## Counting the marks

The exact identity
$$
f_s(t)-f_s(s)=\frac{\sqrt N\,b(t-s)^2}{\sqrt t\,(\sqrt t+\sqrt s)^2}
$$
holds throughout the cell. Here the denominator exceeds one. The distance from $s$ to its boundary with a neighbor of denominator $d$ is $1/[b(b+d)]$, at most $1/[b(B+1)]$. An outer endpoint can equal its center and contributes zero distance. Consequently $U-C\le\sqrt N/[b(B+1)^2]$.

Search $u=C+jm+i$ with a single shared baby table $0\le i<m$. For a nonempty interval there are $1+\lfloor(U-C)/m\rfloor$ giant marks. There are at most $O(B^2)$ cells and $\sum_\text{cells}1/b\le B$ because each denominator $b$ has at most $b$ numerators. The total giant count is
$$
G\le \#\text{cells}+\frac{\sqrt N}{m(B+1)^2}\sum_\text{cells}\frac1b
=O\!\left(B^2+\frac{\sqrt N}{mB}\right).
$$
The default choice makes both $m$ and $G$ of order at most $N^{1/5}$. This removes the factor of $\log N$ from the full hyperbolic menu's mark-count bound on this balanced interval. Bit complexity includes exponentiation and batched modular polynomial arithmetic. The resulting bound remains $\widetilde O(N^{1/5})$.

## Returning a factor

The public marks are $x^i$ and $x^{aN+b-C-jm}$ modulo $N$. The guard examines $x^i-1$ through $i=m$. It either finds a divisor, rejects insufficient global order, or establishes local baby-mark distinctness at every prime divisor. At a true tuple, $aN+b-(aq+bp)=(p-1)(aq-b)$ gives equality modulo $p$. A match modulo $N$ decodes via $(aq+bp)^2-4abN=(aq-bp)^2$. Every other retained giant is checked against all babies by the previous product/remainder-tree collision decoder. A reported gcd is verified. The final block can include padded baby indices; a nontrivial collision there still gives a valid divisor. Exact matches are decoded only inside $[C,U]$.

A Farey miss alone does not certify primality. The wrapper calls the existing complete search whenever the balanced branch misses, sharing the already certified base. Its all-input complexity still has fifth-root scale with polylogarithmic factors. A fixed positive cap on giant steps per cell yields an additional bounded experimental mode without a coverage guarantee.

[Reference for the modular weighted collision engine](https://arxiv.org/abs/2010.05450). The independent replay is in [farey_checks.py](farey_checks.py) with [results](farey_checks.json).
