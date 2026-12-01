# Shared-tooth sieving: one scan per multiplier covers many tooth centers

The strongest form of the shared-tooth idea, verified and placed honestly
(`shared_tooth_sieve.py`, `all_ok`).

## The identity and the shared decode

For `N=pq` and coprime `a,b>0`, with `S=aq+bp`, `D=aq-bp`:
```
S^2 - D^2 = 4 a b N = 4 M N,    M = ab,
```
so the discriminant `4MN` depends only on the PRODUCT `M`, not on `a,b`. Scanning
`S` upward from `ceil(2 sqrt(MN))` and testing whether `S^2 - 4MN` is a perfect
square `D^2` finds the true `S=aq+bp` for the best `(a,b)` with `ab=M` (where
`a/b ~ p/q`, so `D` is small and `S ~ 2 sqrt(MN)`). The decode needs **no**
knowledge of `a,b`:
```
aq = (S+D)/2   =>   gcd((S+D)/2, N) = q,
```
so one `S`-scan at a given `M` resolves **every** factorization `(a,b)` of `M` at
once. Verified: a blind scan at a single `M` recovers the factor with no `(a,b)`
input; a highly composite `M` carries more centers (`d(M)` of them) per scan
(e.g. `M=2520` covers 48).

**Correction (distinct witnesses, `shared_tooth_test.py`).** Sharing the *curve*
is not sharing the *evaluation*. When `gcd(M,N)=1`, distinct coprime pairs of one
`M` have distinct `S` (if `S` and the product `MN` agree they are the same
unordered pair; the swap forces `p|q`). So a single `S`-value hits one tooth; a
scan covers the teeth whose `S` falls in its window. The real computational reuse
is only the *overlap* of `S`-windows: measured reduction `4x / 1.43x / 1x` for
complete / partial / disjoint windows. (A squarefree `M` with `k` prime factors
has exactly `2^{k-1}` coprime pairs: `M=3570=2·3·5·7·17` → 16, verified.)

## What the shared allocation buys (measured)

- **Correctness:** 32/32 balanced semiprimes factored, 24–48 bits.
- **Highly-composite-M budget order** beats sequential `M` by a measured
  **5.49x** fewer `S`-tests (median 5,303 vs 29,100 at 44-bit) — more tooth
  centers covered per unit of scan, exactly the shared-coverage strategy.
- **Scaling:** total `S`-tests vs `N` measured slope **0.292** (`<= 1/3`),
  the Lehman/Hart `N^{1/3}` family (often a bit under for balanced `N`, where a
  small composite `M` hits quickly).

## Honest placement

Shared-tooth sieving is **Lehman (1974) / Hart one-line factoring (2012)**,
deterministic `O(N^{1/3})`. That is **worse** than:
- the `N^{1/4}` box / signed-gap torus (`signed_gap_torus.py`),
- the `N^{1/5}` Harvey–Hittmeir global order-finding sweep,
- and GNFS `L[1/3, 1.923]` (`~2^83`).

At 928 bits `N^{1/3} ~ 2^309`. The shared-`M` decode (one gcd for all `(a,b)|M`)
and the highly-composite-`M` ordering are genuine **constant/log-factor**
efficiencies within the Lehman family — they do not change the `1/3` exponent.
Changing the scan coordinate (scanning `S` only in the short window just above
`2 sqrt(MN)`) is the Lehman window, already built in. No crack; RSA-280 stands.

The lever that would matter is the same one every route here reaches: a public,
vanishing-density way to pick the *winning* `M` (equivalently the gap region)
without scanning `~N^{1/3}` of them. None is known.

### Sources
Lehman, *Math. Comp.* 28 (1974) 637–646; W. Hart, "A one line factoring
algorithm," *J. Aust. Math. Soc.* 92 (2012); Harvey–Hittmeir (arXiv:2006.16729,
2010.05450) for the `N^{1/5}` refinement of the Lehman family. Code:
`shared_tooth_sieve.py`.
