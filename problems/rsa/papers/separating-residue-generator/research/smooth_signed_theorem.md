# Generating separating residues by signed projection and prime-power checkpoints

Dom the Developer · 3 December 2026

Let $N=pq$ for distinct odd primes. Choose a public positive integer $L$ supplied with its prime-power decomposition. Let $b$ be the bit length of $N$. For signs $s,t$ put $g=\gcd(p-s,q-t)$, $A=(p-s)/g$, $C=(q-t)/g$ and
\[
 V_L=\min_{s,t}\min\{A/\gcd(A,L),\ C/\gcd(C,L)\}.
\]
A signed projection followed by prime-power checkpoints gives a verified splitter in expected $\widetilde O(1+\sqrt{V_L})\operatorname{poly}(b+\log(2L))$ bit operations using the original fast collision search. If $V_L$ and the description and construction costs of $L$ are polynomial in $b$, the expected bit cost is polynomial on that family. The generator receives $N$ and its public settings. The four hidden ratios enter only the proof.

## Construction

First check whether $N+1$ is a square to cover twin primes. The signed construction chooses a uniform unit $D$, computes the Jacobi symbol $J$ and samples a nonidentity projected norm-one point $y=h^{N-J}$ in the quadratic algebra. A proper gcd during sampling already splits the input. For local signs $s=(D/p)$ and $t=(D/q)$ the groups containing $y$ have coprime orders $A$ and $C$. See [the signed projection theorem](signed_projection_theorem.md) for sampling and its bounded expected rejection cost.

Write $L=m_1\cdots m_k$ as powers of distinct primes. Starting from $y_0=y$, take $y_i=y_{i-1}^{m_i}$. At each checkpoint $y_i=(u_i,v_i)$, including $i=0$, emit $u_i-1$ and $v_i$. The checkpoint generator uses no gcd or hidden group order. Apply the one-gcd stream decoder to these residues. A single term with an exclusive zero modulo either prime suffices.

**Why this survives a global identity.** Suppose $i$ is the first index with $y_i=1$ globally. Immediately before that block, the two local periods are coprime divisors of the same prime power $m_i$. At least one period is one. Both periods cannot be one because $y_{i-1}$ was globally nonidentity. Thus the previous point is the identity at exactly one prime, and one of its two emitted residue coordinates separates the factors.

**Why the remaining window suffices.** After all blocks the local periods divide $A/\gcd(A,L)$ and $C/\gcd(C,L)$, respectively. These numbers remain coprime. If the final point is globally nonidentity and the stream has missed, both local periods exceed one and differ. At width squared at least their smaller ambient order, the original difference cover guarantees a coordinate difference separating the factors. When the smaller reduced order is one the checkpoint stream alone always suffices for this sign choice.

**Expected cost.** On a uniformly drawn unit $D$ each sign pair occurs with probability $1/4$. Nonunit draws can give an earlier factor. All nonidentity samples on the favorable sign choice succeed at a sufficient width. Four fresh trials at each dyadic width have failure probability at most $(3/4)^4<1/2$ after reaching $\lceil\sqrt{V_L}\rceil$. The pre-threshold geometric sum and the summable post-threshold tail yield the displayed bound, using the collision routine's quasi-linear dependence on width. The extra powering costs $O(\log(2L))$ ring operations per setup. The checkpoint decoder uses one gcd and at most $2(k+1)$ modular products. Setup gcds and collision-search gcds have separate costs. Fixed $D$ experiments test one sign pair per input. The expected bound uses fresh uniform choices across trials. Classical smooth-order factoring includes [Williams's p+1 method](https://cir.nii.ac.jp/crid/1360011143837781120).

## How often small residual orders occur

Fix $K>0$ and choose distinct primes uniformly from $[X,2X]$. The following estimate applies even if the exponents in $L$ are arbitrarily large, provided every prime dividing $L$ is at most $B=(\log X)^K$. The smooth part of a positive integer is its largest divisor supported on primes at most $B$.

For a uniform prime $p$ in this interval and either sign, bound the probability that the smooth part of $p\pm1$ exceeds $H$. Every qualifying prime is counted by at least one $B$-smooth divisor $d\ge H$ of $p\pm1$. Only $d\le 2X+1$ occurs. There are at most $X/d+2=O(X/d)$ such integers in the interval for each $d$. Divide by the number of primes, asymptotic to $X/\log X$. For any fixed $0<s<1$ the probability is therefore at most
\[
 O(\log X)H^{-s}\prod_{\ell\le B,\ \ell\ \mathrm{prime}}(1-\ell^{s-1})^{-1}.
\]
Indeed $1/d\le H^{-s}d^{s-1}$ on the tail. The log of this Euler product is $O_s(\sum_{j\le B} j^{s-1})=O_s(B^s)$. Choose $s=1/(4(K+1))$ and $H=\exp(\sqrt{\log X})$. The probability tends to zero. A union bound applies to both signs and both primes. The [shifted-gcd density theorem](signed_density.md) bounds all four $g$ by $(\log X)^3$ outside another set of density zero. Since $\gcd(A,L)$ divides the smooth part of $p-s$, and likewise at $q$, with probability tending to one
\[
 V_L\ \ge\ \frac{X-1}{(\log X)^3\exp(\sqrt{\log X})}.
\]
Thus the sufficient width parameter remains $N^{1/4-o(1)}$ on a density-one population of balanced prime pairs. This bounds the parameter. Incidental coordinate collisions may finish earlier, and other generators may exploit different information.

## Reproducible evidence

Use Python 3.12 with python-flint 0.9.0. From the research directory run `python smooth_controls.py`. Timings vary across runs. The fixed public envelope is $2^b$ times the largest power at most 31 of every odd prime at most 31. All comparisons use $D=-1$, width cap 256 and seed $23746819+b$ unless a different seed is explicitly given.

| Cohort | Signed projection alone | Signed projection with checkpoints |
|---|---:|---:|
| Three constructed products of 254, 1,024 and 8,192 bits | 0/3 | 3/3 |
| Nine ordinary frozen products of 512 to 8,192 bits | 0/9 (original matched run) | 0/9 |
| Additional 240-bit composition example | 0/1 | 1/1 |

The three examples use $p=2^a-1$ and $q=k3^e+1$. The original best signed parameter had 121, 495 and 3,936 bits, respectively. All three have $V_L=1$. The Mersenne factors have Lucas–Lehmer checks. For $q$ a base with $a^{q-1}=1$ and $\gcd(a^{(q-1)/3}-1,q)=1$ forces the local order at every prime divisor to be a multiple of $3^e>\sqrt q$. This certifies primality. The 8,192-bit example has factors of 4,253 and 3,939 bits and its four original shifted gcds are 4, 2, 2 and 6. It split in 0.832 seconds from 24 generated residues. Its Mersenne factor also favors direct smooth $p+1$ methods.

The separate 240-bit example tests whether combining the operations can help at identical settings. Let $r=2^{89}-1$, $p=2^{31}r-1$ and $q=4\cdot268435683r-1$. The two $+1$ orders share the large prime $r$. After removing their gcd they are $2^{29}$ and $268435683$. The signed projection alone and smooth powering of the same unprojected norm-one sample each missed all 348,502 scalar differences up through width 256. The 24 unprojected checkpoints also missed. The composition yielded a proper gcd from its checkpoints. For both factors the replay verifies a norm-one point with $(m+1)$-th power one and with $((m+1)/r)$-th power nonidentity at every local prime divisor. Every divisor prime $t$ therefore satisfies $r\mid t\pm1$ and $t\ge r-1>\sqrt m$. The comparison is specific to the stated sample and budget.

On $N=77$, seed zero gives the global identity after two blocks, and the decoder returns $\gcd(21,77)=7$. On each ordinary control the replay verifies both the checkpoint residues and every candidate coordinate difference at every dyadic width through 256. Generator and window timings exclude fixture certification and post-run checking. The bit length, power budget and control inputs are recorded in [the results](smooth_results.json).
