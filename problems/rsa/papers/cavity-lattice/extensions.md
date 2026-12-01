# Higher-Order Sawtooth Cavities
*December 1, 2026 · @domthedeveloper*

Companion to The Geometry of Empty Cavities. Complete written proofs below. These results do not establish a new unconditional factoring exponent, solve RSA-280, or beat GNFS.

## 1. Arbitrary affine and polynomial lifts

Let \(H\mid M\mid H^2\), \(\gcd(N,M)=1\), and \(x=r+Hi\) with \(r\) a unit modulo \(M\). Put \(v=r^{-1}\pmod M\). Then
\[
y\equiv Nv-NHiv^2\pmod M.
\]
Proof: \((r+Hi)(v-Hiv^2)\equiv1-H^2i^2v^2\equiv1\pmod M\). Multiplication by \(N\) proves both directions. The primes dividing \(H,M\) coincide, so the unit branches modulo \(H\) suffice. For \(M=m^k\), use \(H=m^{\lceil k/2\rceil}\); cubic and fourth-power lifts share the same branch count.

More generally, for \(H\mid M\mid H^{s+1}\), the exact formula is
\[
y\equiv Nv\sum_{j=0}^s(-Hiv)^j\pmod M.
\]
Multiplication by \(r+Hi\) telescopes to \(N(1-(-Hiv)^{s+1})\equiv N\pmod M\). This gives a polynomial shear of degree \(s\), using \(m^{\lceil k/(s+1)\rceil}\) source branches. It does not yield a fast polynomial-floor counter.

## 2. Exact weighted polygon counting

On \([L,U]\), the upper chord is \(h(x)=N(L+U-x)/(LU)\), and the lower bound is the maximum of tangents \(t_c(x)=N(2c-x)/c^2\) at \(c=L,(L+U)/2,U\). Convexity gives \(t_c(x)\le N/x\le h(x)\). For positive integer weights \(a,b\), every divisor pair has integer \(K=ax+by\) in the rounded range hull of \(F(x)=ax+bN/x\). Convexity and the derivative identify the endpoints and clamped stationary point \(\sqrt{bN/a}\) as the extrema. Intersect the polygon with \((K_0-ax)/b\le y\le(K_1-ax)/b\).

**Theorem.** A fixed collection of rational upper and lower lines can be counted exactly under \(xy\equiv N\pmod M\), using \(O(J^2)\) source segments for \(J\) lines and two Euclidean floor sums per unit branch per segment.

Proof: partition integer source positions at the floor of every pairwise intersection and its successor, including the original endpoints. The line order is fixed in each segment (an equality is isolated or harmless). Take the maximum lower line \(\ell\), minimum upper line \(h\); skip a segment with \(\ell>h\). Within a branch \(x=x_0+Hi,\ y=y_0+y_1i+Mj\), the number of allowed \(j\)'s at \(i\) is
\[
\left\lfloor\frac{h(x)-y_0-y_1i}{M}\right\rfloor+
\left\lfloor\frac{y_0+y_1i-\ell(x)}{M}\right\rfloor+1.
\]
The affine floor-sum reciprocity from paper.md evaluates these sums without scanning the source interval. Sum disjoint segments and branches. For a fixed number of lines and B-bit arithmetic, the cost is \(O(HB\,\mathsf D(B))\) bit operations with a conservative arithmetic cost \(\mathsf D\); no reusable index. In general charge line sorting/intersections and every segment. The C implementation uses at most six lines.

**Weighted rank theorem.** Fix the original geometry and lower weighted bound. The count is nondecreasing in the upper weighted bound. A positive count permits bisection to the least surviving integer \(K\). All true factor pairs at this coordinate are obtained by testing both roots of \(ax^2-Kx+bN=0\) for integrality, source membership and exact divisibility. After checking both roots, increase the lower bound to \(K+1\). Exhaustion certifies the interval; budget exhaustion never does. Each selected target costs \(O(B)\) count queries. The decoder can skip many distinct lattice points sharing the same weighted coordinate.

## 3. Higher-order curved strips

Write \(x=L+u\), \(0\le u\le\Delta=U-L\), and \(T_d=(N/L)\sum_{j=0}^d(-u/L)^j\). For even \(d\), multiplying by \(x\) gives
\[
xT_d=N(1+(u/L)^{d+1}),\qquad xT_{d+1}=N(1-(u/L)^{d+2}).
\]
Hence \(T_{d+1}\le N/x\le T_d\). The width is exactly \(Nu^{d+1}/L^{d+2}\), and the continuous volume is \(N\Delta^{d+2}/((d+2)L^{d+2})\). For balanced intervals and fixed \(d\) this is \(O(\Delta^{d+2}/N^{d/2})\), giving the constant-volume exponent \(1/2-1/(d+2)\). Small volume does not guarantee few lattice points.

**Exactness theorem.** If \(M>N\max((\Delta/L)^{d+1},(\Delta/L)^{d+2})\), any integer pair in the curved strip satisfying \(xy\equiv N\pmod M\) has \(xy=N\). Indeed its absolute product defect is bounded above by the right-hand side and is a multiple of \(M\); strict inequality forces zero. All true divisor pairs are in the strip.

**Reduction.** A uniform algorithm counting these curved lattice strips in time polynomial in the input bits and degree would yield polynomial-time factoring of balanced semiprimes. Cover a public balanced factor range by a constant number of consecutive subintervals with \(\Delta/L\le1/2\) (the constant depends on the balance promise). Take \(M=1\) and the least even \(d\ge\lceil\log_2N\rceil+1\); the defect is strictly below one. Thus each count is an exact divisor count. Bisection using the same construction on subintervals recovers a proper divisor in \(O(\log N)\) calls. Coefficients have polynomial bit length in the degree and input bits. The required counter remains unproved.

A polynomial floor sum admits an exact periodic decomposition:
\[
\sum_{i<n}\lfloor P(i)/D\rfloor=(\sum_{i<n}P(i)-\sum_{i<n}(P(i)\bmod D))/D.
\]
For \(P\in\mathbb Z[X]\), the residues repeat modulo \(D\), but storing one full period costs \(D\) entries and need not be efficient in input bits. The capped C reference scans source positions; it does not claim an implicit curved-strip algorithm. Its direct-divisibility count is a control, not an acceleration.

## 4. Experimental evidence

C11/GMP, GCC -O3 -Wall -Wextra -Werror, Intel Xeon Platinum 8573C. Python exact rational enumeration independently checked 9,222 polygon counts, 1,000 exact divisor counts under the defect/modulus promise, and 331 curved counts. Weighted ranks: 500 checks, 223 verified splits, 271 complete exclusions, six LIMIT results. Adaptive subdivision adapter: 100 checks, 25 splits, 68 empty intervals and seven unknown; no incorrect witness or exclusion. Large controls reuse the preceding seeded prime pairs; the containing windows are supplied and are not derived from N.

| Nominal bits | Weighted rank queries | Targets | Seconds |
|---:|---:|---:|---:|
| 512 | 74 | 1 | 0.0373 |
| 1024 | 160 | 1 | 0.2025 |
| 2048 | 331 | 1 | 1.1178 |

For the 40-bit nominal cohort with width approximately \(N^{1/3}\), median containing-window counts were 1321.5, 1, 1 for upper degrees 2,4,6. The eight blind windows had 0,8,8 empty results respectively. The direct scan was charged. In the two nominal 2048-bit fifth-root blind controls, median log2(count+1) fell from 200.579 (three tangents) to 188.858 (weighted mod 900), 183.951 (weighted mod 27000), 179.044 (weighted mod 810000); none of these was excluded.

RSA-280, under the equal-width 464-bit factor promise, geometric midpoint:

| Side | log2 counts, three tangents | weighted mod 900 | weighted mod 810000 |
|---|---:|---:|---:|
| Lower | 913.008 | 901.287 | 891.473 |
| Higher | 913.008 | 901.273 | 891.459 |

Both bounded weighted searches stopped after 10 queries with zero decoded targets. Adaptive subdivision visited eight cells and used 80 queries per side, with zero excluded cells, zero decoded targets and nine pending cells per side. Both returned unknown. No factor was recovered. The fourth-power modulus requires up to 900 branches per segment, versus 30 for modulus 900. The reduction in counts is not a measured speedup over GNFS.

Cost ledger: T_build=0 for the reusable index; T_setup includes line intersections, branch enumeration and inverses; T_online includes every floor sum, rank query and cell; T_verify is exact square and division checks; S_index=0; S_peak includes arithmetic scratch space, geometry and the bounded adaptive cell queue. The reference curve counter charges every position and degree-dependent big-integer arithmetic. Classical Coppersmith high-bit recovery already operates near the fourth-root scale. No superiority or priority claim is made.

References: R. S. Lehman, Factoring Large Integers, Math. Comp. 28 (1974), 637–646; Don Coppersmith, Finding a Small Root of a Bivariate Integer Equation; Factoring with High Bits Known (1996); Richard Sladkey, A Successive Approximation Algorithm for Computing the Divisor Summatory Function, arXiv:1206.3369 (2012). The written proofs are not Lean-checked.

## Build

    gcc -O3 -Wall -Wextra -Werror -std=c11 engine.c -lgmp -o engine
    gcc -O3 -Wall -Wextra -Werror -std=c11 curve.c -lgmp -o curve
    gcc -O3 -Wall -Wextra -Werror -std=c11 rank.c -lgmp -o rank

engine input: N L U V H M a b Klo Khi (a=b=0 disables clipping; V=U full count).
curve input: N L U even_degree M position_cap.
rank input: N L U H M a b max_queries max_targets.
Rank statuses are FOUND, EMPTY, LIMIT, INVALID; all exclusions are interval-local. A gcd with M can return a verified factor outside the interval.

Opt-in from code/atlas-maps:
    solve(N, cavity_window=(L,U), cavity_options={"max_cells":8,"max_queries":256})
The usual solve portfolio is unchanged. Build rank first; this adapter uses a bounded queue of disjoint cells and independently checks factors. Empty requires complete coverage; unknown does not imply empty.
