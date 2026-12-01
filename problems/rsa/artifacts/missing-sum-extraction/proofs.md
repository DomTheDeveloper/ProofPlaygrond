# Missing-sum experiments: mathematical audit and complete extensions

Audit date: November 30, 2026 (America/Los_Angeles). Source input: the seven files in `missing_sum_experiments.zip`. Repository context: `DomTheDeveloper/math`, base commit `22842c08f2e4788e6ec4dcc6efab2e05b4982928`, especially `problems/rsa/papers/missing-sum/paper.tex`, `code/missing-sum/`, `papers/sum-residues/`, and `papers/power-sum-fibers/`.

## Findings that change the interpretation

The elementary identities and local residue characterization are correct under their stated semiprime and coprimality hypotheses. They justify exact filtering and recovery after an exact sum is found. The uploaded cost headline needs correction:

- `extract.py` and `cov.py` allocate the whole interval with `numpy.arange`; they are not segmented sieves.
- `wall.py` computes cardinalities, not an executed full CRT extraction. The `mitm_strategy` inside `extract.py` is not called by its main program. `mitm2.py` provides the actual small MITM recovery runs.
- A half-list memory estimate is not the MITM running time. The implemented MITM scans arithmetic progressions and must charge these visits. An improved sorted interval join must still charge its output.
- A slope fitted to small examples is not the asymptotic exponent. For consecutive small primes with product just exceeding a balanced sum interval, the CRT list cardinality is `2^(b/2 - Theta(b/log b))`; its exponent divided by `b` tends to `1/2`, not `0.41`.
- The leading GNFS asymptotic term evaluates to roughly `2^117` at 2048 bits, but this is neither a measured operation count nor a finite-size security estimate.
- `verify.py` has no seed although the README says seeds are fixed. The other uploaded randomized scripts set their own seeds.
- The generator's `bits` is a budget label, not an enforced output bit length. For the even bit budgets used here, products are generally one or two bits shorter. `wall.py` does fit against observed `N.bit_length()`, which is appropriate.

These corrections concern these algorithms and these tests. They establish no general factoring lower bound and do not rule out a different use of the residue information.

## 1. Exact Carmichael-to-totient recovery

**Theorem.** If `N=pq` for distinct primes, let `lambda=lcm(p-1,q-1)`. Then

\[
\varphi(N)=\lambda\gcd(N-1,\lambda),\qquad s=p+q=N+1-\varphi(N).
\]

**Proof.** Put `g=gcd(p-1,q-1)`, `p-1=gx`, and `q-1=gy`, where `gcd(x,y)=1`. Then

\[
\lambda=gxy,\qquad N-1=g(gxy+x+y).
\]

Any prime dividing both `xy` and `x+y` would divide both `x` and `y`. Hence `gcd(xy,x+y)=1` and

\[
\gcd(N-1,\lambda)=g\gcd(gxy+x+y,xy)=g.
\]

Therefore `lambda*g=(p-1)(q-1)=phi(N)`, and expansion proves the second identity. □

Given exact `N` and exact `lambda`, the gcd, multiplication, integer square root, parity and product checks recover the factors in polynomial bit complexity. The experiment computes `lambda` from the known factor labels. It does not provide an `N`-only method for obtaining `lambda`. The identity is not valid for unrestricted composite inputs: `N=30` has `lambda=4`, but `lambda*gcd(29,4)=4 != phi(30)=8`.

## 2. Exact local sum sets

For `gcd(N,m)=1`, define

\[
R_m(N)=\{x+Nx^{-1}\pmod m:x\in(\mathbb Z/m\mathbb Z)^\times\}.
\]

This definition uses the complete unit-product fiber. It is valid even when the true prime factors are unknown. If `N=pq`, the actual `p+q mod m` lies in this set.

For odd `m`, multiplication by two is invertible, so

\[
s\in R_m(N)\iff s^2-4N\text{ is a square modulo }m.
\]

Indeed, a pair `x,y` yields `(x-y)^2=s^2-4N`. Conversely, a square root `d` yields `x=(s+d)/2`, `y=(s-d)/2`; their product is `N`, so both are units. This proof works for odd composite moduli as well as primes. The number of square roots, however, need not be at most two over a composite ring.

### Odd prime count

**Theorem.** For an odd prime `ell` not dividing `N`,

\[
|R_\ell(N)|=\frac{\ell+\chi_\ell(N)}2.
\]

**Proof.** On the `ell-1` nonzero residues, the involution `x -> N/x` has `1+chi_ell(N)` fixed points. Each orbit has one or two elements. Over a field, two units have the same sum exactly when they are the two roots of the same quadratic `X^2-sX+N`; hence the sum map identifies precisely these involution orbits. The orbit count is `((ell-1)+(1+chi))/2`. □

An important exception to naively extending the proof: for `N=1,m=9`, `R_9(1)={2,7}`, while the involution has four orbits. The sum `2` has roots `1,4,7`; composite rings allow several orbits to have the same sum.

## 3. Complete odd-prime-power formula

Let `ell` be an odd prime, `e>=1`, and `gcd(N,ell)=1`. Define

\[
Z_e(\ell)=1+\frac{\ell-1}{2}
\sum_{j=1}^{\lfloor(e-1)/2\rfloor}\ell^{e-2j-1}.
\]

An empty sum is zero. Then

\[
|R_{\ell^e}(N)|=
\begin{cases}
\ell^{e-1}(\ell-1)/2,&\chi_\ell(N)=-1,\\
\ell^{e-1}(\ell-3)/2+2Z_e(\ell),&\chi_\ell(N)=1.
\end{cases}
\]

**Proof.** If `N` is a nonresidue modulo `ell`, an allowed discriminant can never be zero modulo `ell`. Each nonzero square discriminant lifts to a square for every lift of `s`, by the nonsingular square-root lifting rule. Thus every allowed residue modulo `ell` has all `ell^(e-1)` lifts.

If `N` is a residue, choose a unit square root of `N` modulo `ell^e`. Exactly two allowed sum classes modulo `ell` are singular, namely `s=+2sqrt(N)` and `s=-2sqrt(N)`. The other `(ell-3)/2` allowed sum classes have all their lifts. In either singular class, the map `s -> s^2-4N` is a bijection from that residue class modulo `ell^e` onto the multiples of `ell`: its derivative `2s` is a unit modulo `ell`, and each lift of the output determines a unique lift of the input. Thus its allowable outputs are exactly the square residues divisible by `ell`.

A nonzero square divisible by `ell` has valuation `2j`, with `1<=j<=floor((e-1)/2)`. For each such valuation there are `(ell-1)ell^(e-2j-1)/2` distinct residues. Including zero gives `Z_e(ell)` outputs in each singular branch. Summing the nonsingular and singular contributions proves the formula. □

Equivalently, with `C_e=|R_(ell^e)(N)|`,

\[
C_{e+1}=\begin{cases}
\ell C_e,&\chi_\ell(N)=-1,\\
\ell C_e-2^{e\bmod2}(\ell-1),&\chi_\ell(N)=1.
\end{cases}
\]

This agrees with Hittmeir's corrected Theorem 3.5 in version 2 of *Integer Factorization as Subset-Sum Problem*. No novelty claim is made. The direct discriminant proof above was independently derived for this audit.

### Consequence for choosing a sieve modulus

If `N` is a nonresidue modulo `ell`, replacing `ell` by `ell^e` does not improve the allowed fraction at all. If `N` is a residue, the allowed fraction decreases, but approaches a positive constant:

\[
\lim_{e\to\infty}\frac{|R_{\ell^e}(N)|}{\ell^e}
=\frac{\ell^2-2\ell-1}{2\ell(\ell+1)}.
\]

For `ell=3`, this limit is `1/12`. For `ell=5`, it is `7/30`. In particular, when `N` is a nonzero square modulo 3, the change `3 -> 9` triples the modulus while retaining exactly two allowed classes; this is a useful constant-factor improvement. Repeatedly increasing one exponent does not keep removing one bit per lift.

## 4. Complete two-adic characterization and counts

Let `N` be odd. For `k>=2`,

\[
R_{2^k}(N)=\{s\pmod{2^k}:s\text{ even and }(s/2)^2-N
\text{ is a square modulo }2^k\}.
\]

Here `s/2` is well-defined modulo `2^(k-1)`, and its square modulo `2^k` is independent of the chosen lift. Equivalently, an even `s` must have `s^2-4N` square modulo `2^(k+2)`.

**Proof.** Given odd `x,y` with `xy=N mod 2^k`, take `u=(x+y)/2`, `v=(x-y)/2`. Then `u^2-v^2=N mod 2^k`. Replacing the representative of `s=x+y mod 2^k` changes `u` by a multiple of `2^(k-1)`, leaving its square unchanged modulo `2^k`. Conversely, from `u^2-v^2=N mod 2^k`, put `x=u+v`, `y=u-v`. Their product is `N`; since `N` is odd, `u` and `v` have opposite parity, so `x,y` are units. Their sum is `s`. □

Testing `s^2-4N` only modulo `2^k` is too weak. For example, `N=1,m=4,s=0` passes that test, although `R_4(1)={2}`.

Define the number of odd square residues modulo `2^t` by

\[
A_t=\begin{cases}1,&t=1,2,\\2^{t-3},&t\ge3.\end{cases}
\]

The cardinalities are:

- `|R_2(N)|=|R_4(N)|=1`.
- `|R_8(N)|=1` for `N=3 mod4`, and 2 otherwise.
- `|R_16(N)|=2`.
- For `k>=5`,

\[
|R_{2^k}(N)|=
\begin{cases}
2^{k-3},&N\equiv3,7\pmod8,\\
2^{k-4},&N\equiv5\pmod8,\\
2\left(1+\displaystyle\sum_{j=2}^{\lfloor(k-1)/2\rfloor}A_{k-2j}\right),
&N\equiv1\pmod8.
\end{cases}
\]

The last formula also works for `k=3,4`. Its limiting density is `1/48`; the other eventual densities are `1/8` and `1/16` as displayed.

**Proof for `N=3,7 mod8`.** The mod-4 condition forces `u=s/2` even, and `u^2-N` is odd. An odd residue is a square modulo `2^k`, `k>=3`, exactly when it is 1 modulo 8. Thus `u=2 mod4` if `N=3 mod8`, or `u=0 mod4` if `N=7 mod8`. This gives one allowed class for `s` modulo 8, hence `2^(k-3)` classes modulo `2^k`.

**Proof for `N=5 mod8`.** Now `u` is odd and `u^2-N` has valuation exactly two. For `k>=5`, it is a square iff `(u^2-N)/4=1 mod8`, equivalently `u^2=N+4 mod32`. The right side is 1 modulo 8, so it has four roots modulo 32, or two roots modulo 16. Counting their lifts in `u mod 2^(k-1)` gives `2^(k-4)` possible sums.

**Proof for `N=1 mod8`.** Choose an odd square root `n` of `N` modulo `2^k` and scale `u` by `n^-1`. This reduces the count to `N=1`. An odd square has four square roots modulo `2^k`, corresponding to two `u` residues modulo `2^(k-1)`. Thus the number of allowable `u` is twice the number of square residues `D=u^2-1` divisible by 8. Besides zero, such a square has valuation `2j>=4`; for a fixed valuation `2j<k`, there are `A_(k-2j)` possibilities. This gives the formula. The geometric series gives limiting density `1/48`. The small cases follow by enumerating modulo 2, 4, 8 and 16. □

The counts agree with the computational observations in Hittmeir's Remark 7.5. These proofs justify their use at every exponent; no claim about priority in the literature is made.

## 5. Scaling covariance and compressed reusable indices

**Theorem.** For any modulus `m` and units `N,c`,

\[
R_m(c^2N)=cR_m(N).
\]

**Proof.** Substitute `x=cz` in `x+c^2N/x`. The map `z -> cz` permutes the units and the expression becomes `c(z+N/z)`. □

Therefore an odd prime-power modulus needs only two signed-sum templates, one for each unit square class. A power of two `2^k`, `k>=3`, needs four templates, represented by 1, 3, 5 and 7. A query chooses its square class, computes a small-modulus scaling root, and scales the chosen template. If only membership is needed, it scales the queried sum back and performs one template lookup.

This is a storage option, not a claim of automatic acceleration. A full product-to-sum Boolean index has `Theta(m^2)` bits in its naive representation; these local templates use `O(m)` bits. A shared quadratic-residue table already also uses `O(m)` bits, without a per-query square root. Explicitly outputting or sorting a scaled list still costs its length. For a composite modulus with many prime factors, the number of unit square classes grows with the number of prime factors, so this compression should be applied locally rather than hiding a global exponential template count.

## 6. Exact CRT counts and interval counts are different

For pairwise coprime moduli `m_i` with `gcd(N,m_i)=1`, CRT gives a bijection

\[
R_{\prod_i m_i}(N)\longleftrightarrow\prod_i R_{m_i}(N),
\qquad |R_M(N)|=\prod_i|R_{m_i}(N)|.
\]

For an interval `I=[L,U]` of `W=U-L+1` integers, let `K` be the number of its locally allowed sums and `r=|R_M|`. Then

\[
r\lfloor W/M\rfloor\le K\le r\lceil W/M\rceil,
\qquad |K-Wr/M|\le r.
\]

The exact formula is

\[
K=\sum_{a\in R_M}\left(
\left\lfloor\frac{U-a}{M}\right\rfloor-
\left\lfloor\frac{L-1-a}{M}\right\rfloor\right).
\]

`Wr/M` is the exact average over a uniformly translated interval modulo `M`; it is not necessarily the actual count in the sum interval of a particular `N`. When `M>W`, each allowed residue class contributes at most one integer, but there can still be many classes. An exact actual residue for `s mod M` would identify at most one candidate; a set containing that residue does not.

### Asymptotic audit of the fitted exponent

Take consecutive odd primes through `y`, stop when `M=product ell` first exceeds a balanced interval of width `W=Theta(sqrt(N))`, and assume none divides `N`. The prime number theorem gives

\[
\log_2 M=b/2+O(\log b),\qquad
k=\#\{\ell\le y\}=\frac{b}{2\log_2 b}(1+o(1)).
\]

Also

\[
\log_2|R_M|
=\log_2M-k+\sum_{\ell\le y}\log_2(1+\chi_\ell(N)/\ell).
\]

The last sum has absolute value `O(log log y)`, uniformly in the choices of signs. Hence

\[
\log_2|R_M|=b/2-\frac{b}{2\log_2 b}(1+o(1)).
\]

This is an asymptotic count for the specified prime sequence. It is not the linear rule `0.41b-3.2`; finite experiments can have an effective slope near that number without proving it stays there. Adding the free mod-4 constraint changes only constant factors. Prime powers with bounded small bases improve constants and do not turn this count into a polynomial.

For an actual 928- or 2048-bit public input, no extrapolation is needed: compute its exact interval width, select the actual moduli, calculate each Legendre symbol, and multiply the exact local counts as integers. This does not enumerate the enormous lists. It also does not determine `K` without a separate interval-counting method.

## 7. The missing MITM running-time term

Write `M=M_A M_B`, `r_A=|R_(M_A)|`, `r_B=|R_(M_B)|`, so `r=r_A r_B`. The uploaded implementation builds both lists and a hash set for the second. It then visits every integer in the interval lying in an `A` residue class. Its visit count `J_A` satisfies

\[
|J_A-Wr_A/M_A|\le r_A,
\qquad J_A\le r_A\lceil W/M_A\rceil.
\]

Thus the operation count is governed by table construction, `r_A` setup iterations, `J_A` hash checks, and exact square tests for survivors. It is not governed solely by `max(r_A,r_B)`. The reported peak is merely a list-length proxy: the two lists, the hash set, temporary construction lists, and Python objects coexist.

A better MITM join writes the CRT representative as

\[
s\equiv A(a)+B(b)\pmod M,
\quad A(a)=aM_B(M_B^{-1}\bmod M_A),
\quad B(b)=bM_A(M_A^{-1}\bmod M_B).
\]

Sort the scaled `B` list. For each `A(a)`, binary-search the one or two wrapped intervals of `B` values for which the combined representative lies in the target interval modulo `M`. If `W<M`, each matching pair produces at most one interval candidate. The total comparison/output cost is

\[
O\big(r_B\log r_B+r_A\log r_B+K\big),
\]

plus constructing/scaling the lists and exact verification of emitted candidates. Multiword arithmetic must additionally be charged. This is output-sensitive and can outperform progression scanning, but the `+K` term cannot be dropped. It is perfectly consistent to have half-lists near `sqrt(r)` while the candidate output is of order `r` for an interval occupying a fixed fraction of a CRT period.

Balancing by products of moduli, as the upload does, is also not the same as balancing by allowed-list cardinalities. A practical partitioner should use the measured logarithms of local counts as its memory weights.

## 8. Interval and correctness details

Under the explicit promise `q<p<=2q`,

\[
L=\lceil2\sqrt N\rceil\le p+q\le
U=\left\lfloor\sqrt{9N/2}\right\rfloor.
\]

Indeed `(p+q)^2/N=p/q+2+q/p` ranges from 4 to 9/2. For odd factors, `(p-1)(q-1)` is divisible by 4, so `s=N+1 mod4`. When `N=2 mod3`, the two nonzero prime residues modulo 3 must differ, so `s=0 mod3`.

The worked example `N=10403` has the correct interval `[204,216]`, and the combined mod-4/mod-3 candidates are `204,216`. The first gives `101*103`. `verify.py` prints the floor lower endpoint 203 instead; that endpoint happens to be filtered out. The same pattern would be a real bug in general code: for `1537=29*53`, the floor lower endpoint is 78, it passes those filters, and its discriminant is `-64`, causing `isqrt` to raise an error. The other uploaded interval functions correctly round upward.

Balance is a promise about factor geometry, not something established by the value of `N` alone. A run on an arbitrary challenge may search this interval as a heuristic region, but failure excludes only this region; it does not exclude other factor ratios or solve the full challenge.

An exact integer-square discriminant must be followed by a positive proper-factor, parity, and multiplication check before success is reported. Exhausting a budget means `unknown`; exhausting a certified interval with no square means no factor pair with a sum in that interval.

## 9. Honest cost records

Use a bit model with `b=bit_length(N)`, small moduli `m_i`, total local table length `P=sum m_i`, interval length `W`, survivor count `K`, and CRT counts `r,r_A,r_B`. A bounded-word implementation may charge small-modulus vector operations as word operations, but cannot treat a 2048-bit integer as one unit-cost word.

The six fields are `(T_build,T_setup,T_online,T_verify,S_index,S_peak)`:

| Strategy | Build/setup | Online | Verification | Storage |
|---|---|---|---|---|
| Shared square flags + full array | Build `P` flags; select `N mod m_i` and rows | `O(kW)` bounded-word vector work in the upload's supported range | One exact square/product check per tested survivor | `O(P)` bytes for flags/rows plus `Theta(W)` machine words and masks |
| True segmented sieve | Same local build/setup | Same worst-case candidate-marking scale; can stop after early success | Same exact checks | `O(P+B)` words for a declared segment size `B`, apart from output records |
| Full CRT enumeration | Build local rows, CRT constants | At least `r` emitted residue operations if the full list is formed | Checks on classes with representatives in the interval | Full list needs `Theta(r log M)` bits; streaming can reduce peak space without removing emitted work |
| Uploaded MITM | Both partial CRT lists and B hash set | `r_A` outer iterations plus `J_A` progression checks | Exact checks after the B membership test | Both partial lists, hash set, and construction temporaries; not just `max(r_A,r_B)` entries |
| Sorted interval MITM | Partial lists, scaling, B sorting | `O(r_A log r_B+K)` comparisons/output after setup | Checks on emitted candidates until success | `O((r_A+r_B)log M)` logical payload bits, plus implementation overhead |
| Cardinality-only calculation | Prime list and Legendre evaluations | Multiply `k` small local counts into an integer of `O(log M)` bits | None of the individual sum candidates is verified | Polynomial in `b` for the stated prime cutoff; does not construct the CRT set |

These are operation-count structures, not benchmark timings. Conservative schoolbook bit bounds multiply the candidate arithmetic by appropriate polynomial factors in `b` and `log m_i`; integer square root and multiplication verification are polynomial in `b`. A complete timing report must separately record reusable build cost, per-input setup, candidate traversal, exact verification, logical/serialized index size, and measured process peak RSS. Host contention, interpreter startup, input generation and known-factor labels should be disclosed separately.

## 10. Reproducible independent checks

`math_checks.py` compares the formulas against direct enumeration of `x+N/x` over units, independently of the discriminant-membership implementation. Its JSON output records the counts and elapsed runtime. The tests cover odd prime powers, all odd product residues for powers of two through `2^10`, the exact two-adic membership condition, and scaling covariance for moduli through 80. They support the written arguments and are not replacements for proofs.

## Primary sources and attribution

1. Markus Hittmeir, *Integer Factorization as Subset-Sum Problem*, arXiv:2205.10074v2, November 9, 2026: https://arxiv.org/html/2205.10074v2 . Theorem 3.5 supplies the corrected odd-prime-power recurrence; Remark 7.5 records two-adic computations. The paper develops the hyperbolic sieve and discusses practical prime-power choices. This audit's complete derivations should be described as checked extensions or implementations of known theory, not discoveries of a new factoring method.
2. J. P. Buhler, H. W. Lenstra Jr., C. Pomerance, *Factoring Integers with the Number Field Sieve* (1993): https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1993e/art.pdf . The standard heuristic leading expression is `exp(((64/9)^(1/3)+o(1)) (ln N)^(1/3) (ln ln N)^(2/3))`. Substituting a bit length into the leading term omits finite-size and implementation costs.
