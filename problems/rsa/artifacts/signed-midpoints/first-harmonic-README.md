# Computing a sawtooth direction from the product alone

28 November 2026 · Computational number theory

We recovered both factors on all 48 generated products from 24 through 96 bits. We also ran a separate, inexpensive size test on 4,096 new 2048-bit products. It certified the first harmonic to absolute error \(1/256\) on two. Both of those certificates crossed the first midpoint threshold. The larger prime was on the left in one case and on the right in the other. The 2048-bit trial produced zero factorizations.

## Inputs and measurements

Let \(N=pq\), with distinct \(k\)-bit primes \(p>q\) and \(N\) occupying \(2k\) bits. A row of OEIS A339116 corresponds to the larger prime \(p\). We search in integer coordinates on that prime axis. A midpoint here is the arithmetic midpoint of the current inclusive integer range. An equal-count median among prime ranks is another cutoff. [OEIS A339116](https://oeis.org/A339116)

| Cohort | Information supplied | Observed outcome |
| --- | --- | --- |
| 4,096 fresh 2048-bit products | One product per call, same factor-size promise for all | Two certified first readings, zero certified first directions |
| 24 archived plus six previously fresh 2048-bit products | Identical public-size calculation | Zero certified readings |
| Four earlier midpoint-conditioned controls | Identical public-size calculation | Zero certified readings with this particular test |
| 48 products from 24 through 96 bits | One product per initial interval calculation, followed by its public interval | 48 certified readings, 26 left and 22 right first decisions, 48 complete factorizations verified |
| 35 and 143 | Each integer and numerical samples of the ordinary zeta function | Recovered 7 × 5 and 13 × 11, checked by division |
| 4,096 full-size real-axis calibration values | Product and a real quotient explicitly calculated from the two known factors, then rounded | All reconstructions within tolerance, largest error 0.002209. This row measures sensitivity only. |

Inputs and answer keys have separate files. The full-size products use reproducible SHAKE256-derived independent candidate streams, round up to the next GMP probable prime, and enforce distinct factors and a full-width product. Every factor passes an additional GMP primality screen with a repetitions argument of 40. Rounding to the next prime gives a gap-weighted distribution. This is a deterministic experimental sample, with 8,192 distinct factors. The four prime factors behind the two full-size certificates were also checked after scoring against every prime base through 514,089 using Euler–Jacobi and the explicit least-witness bound under Dirichlet GRH. The interval enclosure itself depends only on the input size promise. See [the primality theorem](https://www.math.ksu.edu/about/personal/xiannan/papers/QuaResL1ver2Sound.pdf) and [the verified Dirichlet GRH statements](https://math.mit.edu/~drew/grh/).

## Where the two full-size certificates come from

Put \(m=k-1\) and \(s_m=4\pi i m/\ln N\). The principal Dirichlet character omits the two prime factors from its Euler product. Set

\[
F_N(s)=L(s,\chi_{0,N})/\zeta(s)=(1-p^{-s})(1-q^{-s}),\qquad
D_m=F_N(s_m)=2-2\cos\!\left(2\pi m\,\frac{\ln(p/q)}{\ln N}\right).
\]

The quotient means its entire continuation when a quotient of point values would be undefined. Substituting \(t^2/N\) for \(p/q\) defines \(d_N(t)\). The complete feasible interval has lower endpoint \(L=\lfloor\sqrt N\rfloor+1\) and upper endpoint \(U=2^k-1\). The additional bound \(\lfloor N/2^{k-1}\rfloor\) is redundant for full-width products. Throughout this interval the phase lies in \([0,\pi)\), since \(t^2/N<2\) and \(2(k-1)<\log_2 N\). Monotonicity gives the public enclosure \([d_N(L),d_N(U)]\). If the endpoints differ by at most \(1/128\), their midpoint is within \(1/256\) of the true value. The actual arithmetic uses outward-rounded integer intervals at scale \(2^{96}\). [NIST Euler factors](https://dlmf.nist.gov/25.15)

Writing \(a=\arccos(255/256)\), even the simpler upper endpoint condition \(d_N(U)\le1/128\) is equivalent to

\[
\frac{N}{U^2}\ge\exp\!\left(-\frac{2a\ln U}{2\pi m+a}\right).
\]

For \(k=1024\) the right side is approximately 0.980662641842. Products at the upper end of the size range force both primes toward the upper end of their 1024-bit intervals. The variation in their log ratio is then small enough to determine a coarse reading.

| Case | \(N/2^{2048}\) | Public estimate | Public upper endpoint (rounded up) | Later truth | First cutoff value (approx.) | Checked side |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 00146 | 0.983565 | 0.00281394170 | 0.005627884 | 0.00018570820 | 0.00141330248 | Left |
| 01913 | 0.987456 | 0.00163302761 | 0.003266056 | 0.00177447100 | 0.00081925966 | Right |

Both public enclosures have zero as a lower endpoint after outward rounding. In case 01913 the nearest \(1/128\)-grid value is provably zero, although the true scalar is positive. A simple guess \(\min(1/256,\text{public interval midpoint})\) happened to fall within tolerance on 265 of 4,096 inputs. Only two received the interval guarantee. The unrounded size-midpoint estimate landed within tolerance on 25. Outcomes can be checked in [the full-size audit](data/full-audit.json).

## A true midpoint predicate and complete paths

For a subinterval \([a,b]\) of the original feasible range, the only possible multiple of either factor is \(p\). We have \(q<\sqrt N\) and \(2q\ge 2^k>U\). Consequently a product of its consecutive integers has Jacobi symbol zero modulo \(N\) exactly when the interval contains \(p\). For a candidate \(t\), this gives an exact left/right predicate at the cost of an interval product. Fast polynomial interpolation computes many consecutive block products together. We group adjoining blocks before checking the symbols, so the first reading usually retains many possible rows. In the smaller terminal intervals, a gcd test supplies the equivalent nonunit predicate. [Bostan, Gaudry and Schost](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf) · [Kim and Cheon](https://doi.org/10.1090/S0025-5718-2014-02840-8)

The derivative obeys \(|d'_N(t)|\le 8\pi m/(t\ln N)<19/t\). A bracket with at most \(\max(1,\lfloor L/4096\rfloor)\) positions has score width below \(19/4096<1/128\). Six products were tested at each of 24, 32, 40, 48, 56, 64 and 72 bits, and two at each of 80, 88 and 96 bits. The maximum actual error of the initial estimate was 0.001715 rounded up. There were 1,098 arithmetic midpoint probes across the 48 full paths, including the equality probe in every path. A fresh pass verified every cutoff and outcome against the withheld factors. Trial division through the square root independently established primality for all 96 factors.

| 96-bit product | First estimate | Positions left by the first bracket | Complete path length, including equality | Recovered \(p,q\) |
| --- | ---: | ---: | ---: | --- |
| 61834630717879779169948420859 | 0.098516711 | 60,708,356,096 | 42 | 257593479728983 · 240047344299773 |
| 66950260718644248721210930879 | 0.124398085 | 63,170,412,544 | 44 | 269255844826751 · 248649238280129 |

The first path began at 265070338718656 (left), 256868019722656 (right), 260969179220656 (left) and 258918599471656 (left). Initial interval runtimes on this run were 47.40 and 48.42 seconds. Refinement and the final probe took another 1.31 and 1.68 seconds. Each use of a smaller bracket is justified by arithmetic on the input. The entire run uses a simple divisibility check for equality at each midpoint. [All 48 paths](data/full-paths.json) · [Timing and readings](data/block-audit.json)

With initial width \(W=U-L+1\), the natural block count and degree are on a \(\sqrt W\) scale, with polynomial arithmetic costing extra logarithmic factors. The median of \(\log_2\sqrt W\) across the fresh full-size cohort was 510.854. This projection comes from the public interval widths and applies to this block method. The implementation uses explicit resource caps.

## A direction formula using ordinary zeta

With \(\Lambda_2=\mu*\log^2\) the second von Mangoldt function, Dirichlet series multiplication gives \(\sum_{n\ge1}\Lambda_2(n)n^{-s}=\zeta''(s)/\zeta(s)\) for \(\Re s>1\). On a squarefree semiprime, \(F_N''(0)=\Lambda_2(N)=2\ln p\ln q\). The midpoint test therefore becomes

\[
2\ln t\ln(N/t)-\Lambda_2(N)
       =2\ln(t/q)\ln(p/t).
\]

The first logarithm on the right is positive throughout the feasible range. A positive residual selects the right half and a negative residual selects the left half. A zero residual identifies the row. A coefficient enclosure of radius \(\eta\) certifies the sign when it excludes the public threshold \(2\ln t\ln(N/t)\). [Selberg's symmetry formula](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf) · [Definition and semiprime evaluation, Theorem 3.9](https://math.uchicago.edu/~may/REU2024/REUPapers/Saunders.pdf)

The same coefficient gives \(\ln^2(p/q)=(\ln N)^2-2\Lambda_2(N)\). Set \(B=2\pi m/\ln N\). Then \(D_m=2-2\cos(B\sqrt{(\ln N)^2-2\Lambda_2(N)})\). Its sensitivity to the coefficient is at most \(2B^2<42\) for a full-width 2048-bit input, by \(|\sin u|\le|u|\). Project an approximate coefficient onto the feasible range if needed. An absolute coefficient error of \(2^{-14}\) suffices for the original \(1/256\) target.

### Numerical coefficient extraction

Gaussian smoothing at real part 2 gives an expression involving only the ordinary zeta function and the given integer:

\[
G_\tau(N)=\frac{N^2}{\tau\sqrt{2\pi}}\int_{\mathbb R}
e^{-t^2/(2\tau^2)}\frac{\zeta''(2+it)}{\zeta(2+it)}N^{it}\,dt
=\sum_{n\ge1}\Lambda_2(n)(N/n)^2e^{-\tau^2\ln^2(N/n)/2}.
\]

The series for the quotient is absolutely convergent on this line. Fourier transformation of the Gaussian gives the equality. For \(n=p^a\) the coefficient is \((2a-1)\ln^2p\). For \(n=p^a q^b\) with distinct primes it is \(2\ln p\ln q\). With at least three distinct prime factors it vanishes. These evaluations follow by finite differences of a quadratic. In particular \(0\le\Lambda_2(n)\le\ln^2 n\).

On \(N/2\le n\le2N\), use \(|\ln(n/N)|\ge|n-N|/(2N)\). On the remainder use \(|\ln(n/N)|\ge\ln2\) and \(\sum_{n\ge1}\ln^2(n)/n^2<3\) (the integral is 2 and the summand is unimodal with maximum below 0.14). Summing the two sides gives, with \(a=\tau^2/(8N^2)\),

\[
0\le G_\tau(N)-\Lambda_2(N)\le
8\ln^2(2N)\frac{e^{-a}}{1-e^{-a}}+
3N^2 e^{-\tau^2\ln^2(2)/2}.
\]

Taking \(\tau=16N\) puts the **smoothing bias** below \(2^{-14}\) for every 2048-bit input. This evaluates the cost of isolation in frequency. Numerical integration error requires an additional budget. In actual double-precision experiments with \(\tau=12N\), direct quadrature to \(8\tau\) recovered \(7\times5\) from \(35\) (16,801 nonnegative-height samples) and \(13\times11\) from \(143\) (68,641 samples). Harmonic errors were \(7.7\times10^{-12}\) and \(7.8\times10^{-11}\) after checking. These numerical quadratures carry empirical error checks. The final integer products were verified exactly. [Quadrature records](data/ordinary-zeta.json) · [Independent check](data/verification.json)

### A measured obstruction, followed by a correction

In full-size case 02915, \(N-1=4r\), with \(r\) a 2046-bit prime checked against all 152,618 prime bases through 2,053,489 using the same least-witness theorem. This gives \(\Lambda_2(N-1)=2\ln2\ln r\approx1965.207643\). Positivity implies that this single term in the uncorrected Gaussian sum forces \(\tau/N\ge5.8800363\ldots\) before its contribution is at most \(2^{-14}\). [Prime-check record](data/neighbor-primality.json)

We removed that known term and screened the 512 offsets with \(1\le|j|\le256\). In 483 of them a small prime divides \(N+j\) and its fully stripped cofactor is both provably composite and not a perfect power. These integers have at least three distinct prime factors, so their contribution vanishes. After subtracting the known term, the nearest unresolved offset has absolute value 18. The remaining 28 offsets have an upper coefficient bound \(\ln^2(N+256)\).

For these 28 terms the log distance is at least \(|j|/(N+256)\). For distances \(d=257\) and larger inside \([N/2,2N]\), the bound above uses the sharper tail \(e^{-a d^2}/(1-e^{-a(2d+1)})\). An exact rational upper check uses 120 positive Taylor terms for the exponential and upward dyadic rounding. At \(\tau=0.40N\) the resulting bias bound is below \(0.00001179<2^{-14}\). Thus the corrected integral on this actual 2048-bit input has a sufficient scale over 14 times smaller than a necessary scale for the raw integral. Complexity still includes evaluating an integral over heights of order \(N\) in this construction. No full-size integral was numerically evaluated. [Offset evidence and bias calculation](data/corrected-filter.json) · [Related precedent for smoothing and arithmetic correction](https://websites.umich.edu/lagarias/doc/compute.pdf)

### A second representation at low real height

Let \(x=\ln(p/q)/\ln N\) and \(s_*=4/\ln N\). The product formula gives

\[
\Delta=(1-e^{-2})^2-F_N(s_*)=4e^{-2}\sinh^2 x,\quad
D_m=4\sin^2\!\bigl(\pi m\,\operatorname{asinh}((e/2)\sqrt\Delta)\bigr).
\]

Project \(\Delta\) onto its feasible range. The derivative of \(D_m\) with respect to \(\Delta\) has absolute value \(e^2\pi m|\sin(2\pi m x)|/\sinh(2x)\le e^2\pi^2m^2\), by continuity at zero. For \(m=1023\) the last bound is about 76,320,284. Thus error \(2^{-35}\) in \(F_N(s_*)\) suffices. Rounding to the nearest grid point spaced \(2^{-34}\) achieved the indicated tolerance in all 4,096 calibrations. The needed fast numerical evaluator for this modulus-dependent quotient is an open part of this experiment. The November Lean theorem locates its Dirichlet L-function zeros in the open critical strip. The checked theorem statement supplies no cost bound for obtaining this individual value. [MIT verification](https://math.mit.edu/~drew/grh/) · [Waterloo outline](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/) · [Johansson on fixed-character evaluation](https://arxiv.org/abs/2110.10583)

## Literature

The closest direct precedent found for a binary left/right classifier of factor ratios is [Sam Blake's 2023 preprint](https://arxiv.org/abs/2308.12290). The interval algorithm has a direct precedent in [Kim and Cheon](https://doi.org/10.1090/S0025-5718-2014-02840-8). [Bostan, Gaudry and Schost](https://specfun.inria.fr/bostan/publications/BoGaSc07.pdf) give the fast polynomial recurrence method. [Harvey's 2026 ICM lecture](https://doi.org/10.1137/25M1803139) explains where accumulating remainder trees can share computation across many moduli. [Harvey and Hittmeir](https://doi.org/10.1090/mcom/3708) give a faster general deterministic asymptotic than the interval block method used here.

Further leads include [Shunia's November abundance-oracle reduction](https://arxiv.org/abs/2611.34242) and [Stănică's November quadratic-image sieve](https://arxiv.org/abs/2611.06580). The former explicitly budgets oracle calls, while the latter certifies forbidden baby-step residues. [Lagarias and Odlyzko](https://websites.umich.edu/lagarias/doc/compute.pdf) and [Franke, Kleinjung, Büthe and Jost](https://doi.org/10.1090/mcom/3038) address smoothed analytic prime counting. Here the sought quantity is a single \(\Lambda_2\) coefficient. The annotated [earlier reading guide](bibliography/reading-guide.md) and [earlier survey](bibliography/previous-bibliography.md) are included for continuity. The search is thematic and cannot guarantee coverage of every paper.

## Reproduce the results

Python 3, mpmath, NumPy, a C++17 compiler and GMP are sufficient for the mathematical experiments. The PDF figure also uses matplotlib and ReportLab. The JSON files under `data/` include products, first interval endpoints, answer keys, midpoint paths, prime-base checks, and after-the-fact audits. The public programs have no answer-key argument.

~~~bash
python3 run_public.py bounds data/holdout-products.json /tmp/recomputed-first-reading.json
g++ -O3 -std=c++17 block_read.cpp -lgmpxx -lgmp -o /tmp/first-reading-blocks
python3 run_public.py blocks data/bits96-products.json /tmp/recomputed-blocks96.json --exe /tmp/first-reading-blocks --degree 1048576 --maxblocks 32000000
python3 trace_trials.py --output /tmp/recomputed-full-paths.json
python3 assess.py full
python3 assess.py medium
python3 verify.py
python3 ordinary_zeta.py
python3 find_neighbor.py
python3 certify_neighbor.py
python3 corrected_filter.py
python3 certify_selected.py
~~~

The score and replay commands read the packaged data in place. The first, second-reader and trace examples write independent copies into /tmp. Timings may differ. To regenerate the 4,096 moduli use `python3 generate_cohort.py /tmp/first-reading-inputs`. Adding `--small` generates the 48 smaller cases. The lower-width cohort was generated separately. The window and harmonic algorithms described in the earlier guide belong to earlier experiments.
