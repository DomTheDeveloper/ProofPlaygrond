---
title-meta: "The fourth-root limit for Eisenstein arc certificates"
geometry: "margin=0.84in"
fontsize: 11pt
colorlinks: true
linkcolor: teal
urlcolor: teal
header-includes:
  - \usepackage{amsmath,amssymb,booktabs,microtype}
  - \usepackage{mathtools}
---

# The fourth-root limit for Eisenstein arc certificates

*A constructive exponent sequence, a discrete coverage bound, and a conditional sixth-root algorithm*

## 1. The exponent and the arithmetic question

Take a semiprime $N=pq\equiv1\pmod3$ with distinct primes $p,q>3$. We enumerate all integer solutions of
\[
                  a^2+ab+b^2=N,\qquad a\ge b>0 .
\]
When both primes are $1\bmod3$ there are two such solutions. When both are $2\bmod3$ there are none. This follows by unique factorization in the Eisenstein integers: each split prime contributes a choice of conjugate prime, and global conjugation identifies pairs of choices. An inert prime can occur in a norm only to even exponent. The sector selects one associate up to conjugation. Its boundaries would require a square or three times a square. In the split case, two witnesses $(a,b),(c,d)$ give a factor via $\gcd(ad-bc,N)$. The inert answer alone gives no divisor.

**The exact power law.** At lattice multiplicity $m\ge1$, a single block has radius of order $N^{\beta_m}$ and the whole search takes $O_m(N^{\gamma_m}\operatorname{polylog} N)$ bit operations, where
\[
 \beta_m=\frac{m}{4m+2}=\frac14-\frac{1}{8m+4},\qquad
 \gamma_m=\frac{m+1}{4m+2}=\frac14+\frac{1}{8m+4}.
\]
Here $O_m$ permits a constant depending on a fixed $m$. Section 2 separately controls that dependence for growing $m$. Section 3 gives a matching obstruction for a complete cover by these certificates, even when each certificate covers disconnected regions.

| Multiplicity $m$ | Degree at most | Block radius exponent | Whole-search exponent |
|:--|--:|--:|--:|
| 1 | 2 | $1/6$ | $1/3$ |
| 2 | 4 | $1/5$ | $3/10$ |
| 3 | 6 | $3/14$ | $2/7$ |
| 4 | 8 | $2/9$ | $5/18$ |
| Growing with $\log N$ | $O(\log N)$ | $1/4$ | $1/4$ |

![](exponents-and-arcs.pdf){width=94%}

\newpage

## 2. Construction of the block algorithm

Let $\omega=(-1+i\sqrt3)/2$, $\mathcal O=\mathbb Z[\omega]$ and $R=\sqrt N$. The point $\alpha=a-b\omega$ has $\alpha\bar\alpha=N$. In our sector the continuous arc is
\[
 \alpha(b)=\tfrac12\big(\sqrt{4N-3b^2}-i\sqrt3\,b\big),\qquad
                 1\le b\le\lfloor\sqrt{N/3}\rfloor .
\]
Its speed $|\alpha'(b)|=\sqrt{3N/(4N-3b^2)}$ is at most one. A block of consecutive $b$'s therefore fits into a disk of comparable radius $X$ about a known lattice center $c$. At the midpoint choose the nearest integer $a$ while fixing the integer $b$; the centering error is at most $1/2$.

Write $x=\alpha-c$, take $r=2m+1$, and for $0\le i<r$, $k=\min(i,m)$, use
\[
             g_i(x)=N^{m-k}x^{i-k}(x+c)^k.
\]
Every value $g_i(\alpha-c)$ is divisible in $\mathcal O$ by $\alpha^m$, since $N=\alpha\bar\alpha$. In the coefficient of $x^j$, scale the two integer coordinates of $u+v\omega$ by $X^j$. The rows for $g_i$ and $\omega g_i$ form a rank $2r$ integer lattice. Triangular leading terms give determinant
\[
     \det L=\big[N^{m(m+1)/2}\, X^{r(r-1)/2}\big]^2 .
\]
The first vector of LLL with parameter $3/4$ has length at most $2^{(2r-1)/4}(\det L)^{1/(2r)}$. For $|x|\le X$, Cauchy--Schwarz and $|u+v\omega|^2=u^2-uv+v^2\le3(u^2+v^2)/2$ bound the corresponding polynomial $P$ by
\[
    |P(x)|\le C_r N^{m(m+1)/(2r)}X^{(r-1)/2},
      \qquad C_r=\sqrt{3r/2}\,2^{(2r-1)/4}.
\]
If the right side is strictly below $N^{m/2}$, a true $\alpha$ in the disk must give $P(\alpha-c)=0$. Every nonzero multiple of $\alpha^m$ has absolute value at least $N^{m/2}$. Solving this strict inequality gives a sufficiently small constant times $N^{m(r-m-1)/(r(r-1))}$ for $X$. For $r=2m+1$ the exponent is $\beta_m$. Covering a sector of length $O(\sqrt N)$ gives $\gamma_m$.

**Uniform fourth root.** For $m=\lceil\log_2 N\rceil$, we have $N^{1/4-\beta_m}\le 2^{1/8}$ and $C_r^{2/(r-1)}<8$ for $r\ge3$. Thus $X=\lfloor N^{1/4}/16\rfloor$ works for sufficiently large $N$. The dimension and coefficient bit lengths are polynomial in $\log N$, as are LLL, polynomial gcds and real-root isolation. This proves a deterministic $O(N^{1/4}\operatorname{polylog}N)$ bound for the fixed-grid algorithm.

**Exact extraction.** Translate back to $Q(T)=P(T-c)$. The implementation checks $N^{m-j}\mid[T^j]Q$ for each $j<m$ and verifies the disk norm bound with integers. Form $U=Q\bar Q\in\mathbb Z[T]$, conjugating the coefficients only. Reduce $U(T)$ modulo $T^2-zT+N$ to get $A(z)T+B(z)$. An actual point has integer trace $z=2a+b$, and both remainder coefficients must vanish because its minimal polynomial over $\mathbb Q$ is quadratic. Isolate the integer roots of $\gcd(A,B)$ and check $4N-z^2=3b^2$ and parity. The two coefficients cannot both vanish identically for nonzero $U$: that would require $U$ to contain infinitely many different quadratics. Optional finite-field rejection can certify that $Q$ has no admissible root anywhere.

\newpage

## 3. A bound for all the arcs of one certificate

**Discrete coverage theorem.** Fix $m\ge1$ and any nonzero $Q(T)=\sum_{j=l}^h q_jT^j$ with $q_j\in\mathcal O$ and $N^{\max(m-j,0)}\mid q_j$. Write $D=h-l$ for its effective degree and $S_Q$ for the integer $b$ in the sector for which $|Q(\alpha(b))|<R^m$. Then
\[
                    |S_Q|\le D+\frac{4e}{\sqrt3}\,N^{1/4}.
\]
The theorem makes no assumption about how $Q$ was found, the number of intervals in $S_Q$, or coincidences between the intervals from different polynomials.

**Proof.** Put $u_b=\alpha(b)/R$ on the unit circle. In $F(u)=u^{-l}Q(Ru)/R^m$, the term from a nonzero coefficient $q_j$ has magnitude at least $R^{|j-m|}$ in its coefficient. For $j<m$ this follows from the prescribed divisibility; for $j\ge m$ it follows from $|q_j|\ge1$. Some endpoint satisfies $|j-m|\ge D/2$. If needed, replace $F$ by its conjugate reciprocal $u^D\overline{F(1/\bar u)}$, which preserves its magnitude on the unit circle. Its leading coefficient $L$ now satisfies $|L|\ge R^{D/2}$. If $D=0$ the strict sublevel set is empty.

Write $s=|S_Q|$. For $s>D$ choose $D+1$ accepted points at positions $1,1+k,\ldots,1+Dk$ in the sorted list, where $k=\lfloor(s-1)/D\rfloor$. The imaginary coordinates alone give
\[
               |u_i-u_j|\ge \frac{\sqrt3\, k}{2R}|i-j|.
\]
The leading coefficient in the Lagrange interpolation formula is $L=\sum_i F(u_i)/\prod_{j\ne i}(u_i-u_j)$. All values have magnitude less than one. Hence
\[
  R^{D/2}\le |L|\le
  \left(\frac{2R}{\sqrt3\,k}\right)^D\frac{2^D}{D!},\qquad
            k\le \frac{4\sqrt R}{\sqrt3\,(D!)^{1/D}} .
\]
Use $s\le D(k+1)$ and $D!\ge(D/e)^D$. For $s\le D$ the bound already holds. $\square$

**Consequence for explicit covers.** To certify every integer $b$ in the sector using $K$ such polynomials, their effective degrees must satisfy
\[
 \left\lfloor\sqrt{N/3}\right\rfloor
        \le \sum_{i=1}^K D_i +\frac{4e}{\sqrt3} K N^{1/4}.
\]
For polylogarithmic degrees, at least $\Omega(N^{1/4})$ certificates are required. With $K=O(N^{1/6}\operatorname{polylog}N)$, the degrees would have to sum to $\Omega(\sqrt N)$. If additional positions are checked individually or eliminated by another theorem, subtract their count from the left. This is a bound on covering the integer sector by the stated magnitude certificates. A global congruence, compressed calculation, or another arithmetic characterization has a different cost model.

\newpage

## 4. What the programs found

Both solvers receive $N$ and the lattice multiplicity. A separate harness attaches ground-truth factors and compares **all** returned points to direct, unsieved square tests on the full chamber. Timings in the CSVs describe these implementations and this machine.

**Local disks.** We tested all 51 eligible unordered pairs of primes in $[5,60]$ whose residues modulo 3 agree, plus 12 seeded pairs of 8-, 10- and 12-bit primes. The 63 inputs range from 55 to 12,242,101. All 189 full-chamber searches agreed with direct enumeration. Each multiplicity returned two witnesses on the same 21 inputs and zero on the other 42. Increasing $m$ reduced the number of accepted blocks but increased the cost per lattice reduction.

| Multiplicity | Accepted blocks | LLL calls | Total solver time |
|--:|--:|--:|--:|
| 1 | 1,095 | 1,553 | 0.44 s |
| 2 | 724 | 1,040 | 1.73 s |
| 3 | 627 | 910 | 8.20 s |

**Reuse across separated arcs.** For one $Q$ compute $2(|Q(\alpha(b))|^2-N^m)=U(b)+V(b)\sqrt{4N-3b^2}$ exactly with integer polynomials. Isolate the real roots of $U^2-(4N-3b^2)V^2$, then determine the strict sign on each integer interval. This collects every interval on which the same divisibility certificate applies. A second evaluator used Horner arithmetic in the basis $1,z,\sqrt{-3},z\sqrt{-3}$, with $z^2=4N-3b^2$. It agreed at **all 92,579** polynomial-coordinate sign tests on 59 inputs and two multiplicities. No singleton fallback was needed. The global program is a measured illustration of reuse; the uniform running-time proof is for the fixed-grid construction.

| On the same 59 inputs | Local certificates | Certificates after full reuse | With separated intervals |
|:--|--:|--:|--:|
| $m=1$ | 640 | 323 | 0 |
| $m=2$ | 436 | 253 | 5 |

For $N=41{,}449$ a quartic chosen on $55\le b\le62$ covered **exactly** $44\le b\le74$ and $76\le b\le83$. The size ratio at $b=75$ was about $1.00529$. Reduction modulo 13 excluded norm roots of the quartic, so both intervals are empty. The complete search found $(200,7),(123,112)$, yielding $\gcd(200\cdot112-7\cdot123,41449)=181$ and $N=181\cdot229$. The quartic coefficients and integer bounds are in the example JSON.

## 5. When the sixth root is achievable

**Small factor.** If the smaller prime is at most $N^{1/3}$, a Pollard--Strassen search to that bound gives $N^{1/6+o(1)}$ time. In general a bound $q\le N^{2/k}$ gives $N^{1/k+o(1)}$ by the same calculation. The eligible inputs shrink as $k$ increases. [Harvey and Hittmeir, *A deterministic algorithm for finding r-power divisors*, introduction.](https://doi.org/10.1007/s40993-022-00387-w)

\newpage

**Residue of a balanced factor.** Suppose $\sqrt N<p\le2\sqrt N$, $\gcd(M,N)=1$, and $p\equiv u\pmod M$ is supplied. Write $p=u+Mx$. The possible integers $x$ span $O(\sqrt N/M+1)$. At a block center $x_0$, put $y=x-x_0$ and $c=uM^{-1}+x_0\pmod N$. Then $p\mid y+c$. Use the same polynomials $g_i$ over $\mathbb Z$ with this $c$. At the correct $y$ they are divisible by $p^m>N^{m/2}$. The integer lattice has rank $r$ and determinant $N^{m(m+1)/2}X^{r(r-1)/2}$, giving the same radius exponent. The uniform choice of $m$ above gives a constant times $N^{1/4}$ radius. Isolate the integer roots and verify divisibility of each original candidate. The total cost is
\[
          O\!\left((1+N^{1/4}/M)\operatorname{polylog}N\right).
\]
Thus $M=N^{\delta+o(1)}$ gives exponent $\max(0,1/4-\delta)+o(1)$. To reach $1/6$ by this route it suffices to supply $\delta=1/12$.

**Sum residue.** If instead $s=p+q\pmod M$ is known for a product of distinct small primes, solve $t^2-st+N=0$ at each prime. There are at most $2^{\omega(M)}$ CRT classes, where $\omega(M)$ counts the distinct primes. For $M=N^{O(1)}$, $\omega(M)=O(\log N/\log\log N)$, so this costs a subpower factor. Local root computation is inexpensive when every prime in $M$ is $O(\log N)$. The fifth-root and sixth-root numbers derived from hints include their information assumptions; the experiment did not extract the hints from $N$.

For $N=210{,}522{,}825{,}000{,}797$, the same multiplicity-two integer solver recovered $15{,}567{,}437\cdot13{,}523{,}281$ in each run. The entire promised interval was checked, even after finding the factor.

| Input given to the solver | Classes | Candidate integers | Accepted blocks |
|:--|--:|--:|--:|
| $N$ alone with balance promise | 1 | 14,509,405 | 18,512 |
| $N$ and $p\equiv32\pmod{105}$ | 1 | 138,185 | 170 |
| $N$ and $p+q\equiv48\pmod{105}$ | 8 | 1,105,479 | 1,401 |

The CSV also includes a 63-bit modulus with supplied residues and a 127-bit modulus with a larger factor-residue hint. These tests use $m=2$; the asymptotic bound uses growing $m$. The small trials establish correctness and measured counts, not asymptotic timing exponents.

**Why a collection of quadratic signs gives less.** Even if an oracle gave the labeled Legendre symbol of $p$ at each of $k$ distinct odd primes dividing $M$, exactly $\varphi(M)/2^k$ unit classes survive. At $M=3$ a sign selects a unique class. For $M=N^{O(1)}$, the relative density is at least $4^{-k}=N^{-o(1)}$. Thus explicitly enumerating the surviving classes saves at most a subpower fraction of the original candidate density. This calculation leaves other ways of exploiting the signs open. Concretely, $703=37\cdot19$ and $1333=43\cdot31$ are both $73\bmod105$. Their larger primes have the same Legendre signs at $3,5,7$, while the sums are respectively 56 and 74 modulo 105.

\newpage

## 6. Removing the balance promise from the residue reduction

There is a uniform version of the conditional sixth-root result for **every semiprime**. Given $N$ and $u=p\bmod M$ with $\gcd(M,N)=1$, the other class is $Nu^{-1}\bmod M$. Search both classes for a divisor up to $\sqrt N$. For a supplied sum residue, its list of classes already includes both factors. Searching dyadic factor-size bands removes the need to know the size ratio. The same argument can find one nontrivial divisor of any composite if one of its nontrivial divisors has a supplied class.

**Uniform choice of parameters.** Write $L=\lceil\log_2 N\rceil$. In the band $H=2^h\le d<2H$, use the integer lattice of Section 5 with rank $r=L$ and multiplicity $m=h$ (the finitely many tiny inputs can be checked directly). The strict bound is now $|P(y)|<H^m$, because $d^m$ divides each value at a true root. Before the LLL constant, the permitted radius in the quotient coordinate $y$ is
\[
 X_0=\left(\frac{H^{2m}}{N^{m(m+1)/r}}\right)^{1/(r-1)}
     \ge 2^{h(h-1)/(L-1)} .
\]
With integer coefficients, the LLL constant on the radius is $(\sqrt r\,2^{(r-1)/4})^{2/(r-1)}<4$ for $r\ge3$. Taking a sufficiently small absolute fraction of $X_0$ certifies each block. If the guaranteed radius is below one, direct checks on individual integers give the same order of work. For each supplied class, a band contains $O(1+H/M)$ candidate quotient coordinates. The number of blocks is therefore
\[
 O\!\left(1+\frac{2^{h-h(h-1)/(L-1)}}{M}\right)
 =O\!\left(1+\frac{2^{h(L-h)/(L-1)}}{M}\right)
 =O\!\left(1+\frac{N^{1/4}}{M}\right),
\]
since $h(L-h)\le L^2/4$. Scanning $O(\log N)$ bands and doing polynomial work per block proves the uniform bound. This is closely related to classical constructive work on divisors in residue classes and known interval searches. [Coppersmith, Howgrave-Graham and Nagaraj.](https://eprint.iacr.org/2004/339) [Harvey and Hittmeir, sections 2--3.](https://doi.org/10.1007/s40993-022-00387-w)

**Extracting a factor from two Eisenstein witnesses.** For the split semiprimes of Section 1, the determinant $ad-bc$ detects agreement at one prime. The ratios $a/b$ and $c/d$ are roots of $x^2+x+1$ modulo both primes. The ratios are defined because a common prime divisor of $a,b$ would give a square divisor of $N$. For distinct witnesses their choices of conjugate prime agree at exactly one prime after fixing the two orientations: agreement at both forces the same associate, and disagreement at both forces a conjugate associate. The sector rules out both possibilities.

The implementation passed all 45 unordered pairs of primes from 5 through 37 at the proof rank with several moduli, and 12 additional runs with supplied factor or sum residues at rank five. These include pairs with highly unequal sizes. It can test singletons directly when the guaranteed block is very small. The exact small-root certificate is still checked before eliminating any larger block.

\newpage

## 7. Relation to existing factoring bounds

- Cohn and Heninger extend Coppersmith's small-root technique to number-field ideals. The local construction here specializes that lattice principle to Eisenstein norm points. The discrete coverage proof in Section 3 is self-contained. No claim of literature priority is made. [*Ideal forms of Coppersmith's theorem and Guruswami--Sudan list decoding*.](https://arxiv.org/abs/1008.1284)
- Harvey proved deterministic factorization of arbitrary integers in $N^{1/5+o(1)}$ using global modular collisions. Harvey and Hittmeir sharpened the logarithmic factors. These results already allow the $-3$ question to be answered by factoring first. A lower bound for explicit arc covers cannot imply a lower bound for factoring. [Harvey.](https://arxiv.org/abs/2010.05450) [Harvey and Hittmeir.](https://arxiv.org/abs/2105.11105)
- Lenstra and Pomerance gave a randomized algorithm that factors every input with expected running time $\exp((1+o(1))\sqrt{\log N\log\log N})$. It eventually beats $N^{1/k}$ for every fixed $k$. A polynomial in the input bit length would be a much stronger bound. [*A rigorous time bound for factoring integers*.](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/rigorous.pdf)

**A target for further work.** A deterministic, input-only procedure that in $N^{1/6+o(1)}$ time outputs $N^{o(1)}$ possible residues modulo a known $M=N^{1/12+o(1)}$, guaranteed to include one of the prime factors of every semiprime, would complete a uniform conditional sixth-root reduction by Section 6. One can also supply a short list of sum residues for a suitable product of small primes. Increasing the degree of the existing local certificates, or collecting only one quadratic sign per prime and enumerating admissible classes, does not establish the required density reduction. Full factorization of arbitrary composites would additionally require a corresponding guarantee for obtaining a nontrivial divisor at each recursive step.

## Reproduction

Python 3.12.14, SymPy 1.14.0, and GMP were used for the exact computations. The data files are raw outputs. The optional plotting script uses Matplotlib and mpmath. From the unpacked directory, run:

```sh
g++ -O2 -std=c++17 exact_lll.cpp -lgmpxx -lgmp -o exact_lll
python check_identities.py
python benchmark_local.py
python benchmark_global.py
python benchmark_residue.py
python check_dyadic.py
python figure.py
```

For a single full norm search, run `python global_cover.py 41449 -m 2`. The single-case entry point uses SymPy; the benchmark scripts use the bundled C++ source for an exact GMP-based LLL backend. The numeric factors are confined to the benchmark harness and verification. The norm and residue solvers accept the inputs documented in their interfaces.
