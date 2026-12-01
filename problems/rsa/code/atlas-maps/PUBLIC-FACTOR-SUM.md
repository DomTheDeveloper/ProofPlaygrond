# The factor sum as a public count — exact, elegant, and factoring-complete

Pushing the exact-cancellation thread to its cleanest form. Everything here is
verified (`public_factor_sum.py`, `floor_difference_cancellation.py`, both
`all_ok`), and placed honestly.

## 1. `C(N) = sum_a gcd(a,N)` pins `p+q` (collision count = Pillai = Gauss sum)

Three faces of one exact quantity, all verified:

- **Collision count.** `C(N) = #{(x,y) in (Z/NZ)^2 : x^2 ≡ y^2 (mod N)}`. With
  `u=x-y, v=x+y` (a bijection mod odd `N`) the condition is `uv ≡ 0`, and CRT
  gives `C(N) = (2p-1)(2q-1) = 4N - 2(p+q) + 1`. Hence
  ```
  p + q = (4N + 1 - C(N)) / 2,
  ```
  recovered + factored 120/120 in tests. Neither factor appears in the *input*.
- **Gauss sum.** With `g(a,N) = sum_x e(a x^2 / N)`, the identity
  `|g(a,N)|^2 = N * gcd(a,N)` (verified for all `a`, several `N`) gives
  `C(N) = (1/N) sum_a |g(a,N)|^2 = sum_a gcd(a,N)` — **Pillai's gcd-sum function.**
- **Pillai closed form.** `sum_{d|N} d*phi(N/d) = 4N-2(p+q)+1` for `N=pq`. ✓

## 2. Exact modular density (replaces "~1 bit per prime")

For an odd prime `ell` not dividing `N`, the number of surviving factor-sum
residues `s (mod ell)` — those with `s^2-4N` a square mod `ell` — is **exactly**
```
R_ell(N) = ( ell + legendre(N, ell) ) / 2          (verified 422/422 vs brute),
```
so the surviving density over a CRT period is `prod_ell (ell + (N|ell))/(2 ell)`.
Measured example (29 primes): exact density `1.70e-9` vs `2^-29 = 1.86e-9` — the
earlier empirical "~1 bit/prime" is now a theorem, with the exact Legendre
correction `(N|ell)/(2 ell)` per prime.

## 3. An exact HiLo from the secret `D`

With the **public** curve `T_N(x) = (x^2 + N^2/x^2 + 1 - 3N)/(12N)` and the secret
`D = s(p,q)+s(q,p)` (the Dedekind combination), `HiLo(N,x) = sign(D - T_N(x))` is
`+1` if the smaller factor is below `x`, `-1` if above, `0` at the factor —
because `T_N(q) = D` exactly and `x^2+N^2/x^2` is monotone on `(0, sqrt N)`.
Bisection located the factor 40/40 **given `D`**. A certified approximation of `D`
to `< 1/(4 sqrt N)` (~466 bits for RSA-280) suffices to round `p+q`.

## 4. A faster floor-sum DIFFERENCE (the open door from `polyfloor.md`)

PR #265 proved a Taylor-denominator barrier for computing each polynomial floor
sum, and named the open door: "a signed cancellation exploiting both envelopes
together." `floor_difference_cancellation.py` walks it. For the cavity crossing
count `C = sum_{x<n}( floor((P(x)+E)/D) - floor(P(x)/D) )`, the exact identity
```
C = sum_{j>=1} #{ x<n : P(x) ≡ -j (mod D) and E(x) >= j }
```
turns counting into **modular square roots** (quadratic `P`), giving the count for
arbitrarily huge `n` without enumerating positions. Verified: modular machinery
382/382 vs brute; cancellation == direct 5050/5050; a 10^7-position benchmark
matched (C=314) at **12,264x over direct counting**; and `10^1000`-prefix counts
returned in ~0.2 ms. A second identity (for `D=ell^k`, `ell≡3 mod 4`):
`2(b^2-4ac) ≡ 4a(E+1)` forces `delta_{E+1-j} ≡ -delta_j`, pairing a whole offset
band (verified 2000/2000). **Speedups are vs direct counting, not GNFS.**

## 5. The honest crux: every route lands on the same wall

The chain is exact and public in *form*:
```
N  --(compute C(N) or D)-->  p+q  -->  p,q = (s ± sqrt(s^2-4N))/2.
```
But **evaluating `C(N)` is factoring**: `C(N) = 4N-2(p+q)+1`, so a fast `C(N)` *is*
a fast factor sum. The Fourier/Pillai route makes this vivid rather than evading
it:

- `C(N) = sum_a gcd(a,N)`, and `energy(a) = |g(a,N)|^2/N = gcd(a,N)`. The
  "anomalous" frequencies (`energy > 1`) are exactly the `a` sharing a factor with
  `N`. **The first anomalous frequency is the smallest prime factor itself** —
  verified: for 16/20/28-bit `N` the first `a` with `gcd(a,N)>1` was `191, 769,
  14107`, each the smaller prime, reached after ~`sqrt N` scanned frequencies.
  So "sparse anomaly location" = **trial division, O(sqrt N)** — the exponential
  wall, *worse* than GNFS. The anomalies' sparsity (density `~(p+q)/N ~ 2/sqrt N`)
  *is* the hardness of factoring.
- The floor-difference counter is fast only for a **chosen** modulus `D = ell^k`
  (cheap modular sqrt); it counts a modular *relaxation* of "contains a factor
  pair" (`C=0` certifies an empty cavity, `C>0` does not locate). Counting TRUE
  factor pairs needs sqrt modulo a multiple of the unknown factor — factoring-hard
  (Rabin).

**Correction adopted (per review):** that `s(a,N)` (and `C`'s per-`a` terms) are in
`P` does **not prove** the public values hide the factorization. It means only
that an efficient decoder from them to `p+q` would be a polynomial-time factoring
algorithm — unknown, not ruled out by assumption. That decoder *is* the open
problem, stated now in several equivalent clean forms (Pillai gcd-sum, Dedekind
`D`, collision count). None is known; one would be the breakthrough.

RSA-280 is not solved. What this thread delivers is the **cleanest exact
statements of the [ORACLE] equivalence** the program has produced, plus a genuine
fast exact floor-sum **difference** counter — and a precise, verified account of
why each beautiful public-only reformulation lands back on the `sqrt N` / GNFS
wall.

### Sources
Pillai gcd-sum: S. S. Pillai (1933); Broughan, *J. Integer Seq.* (2001/2007).
Quadratic Gauss sums `|g(a,N)|^2 = N gcd(a,N)`: Berndt–Evans–Williams, *Gauss and
Jacobi Sums*. Dedekind reciprocity: Rademacher–Grosswald. Factoring-equivalence of
`sigma(N)`/`phi(N)`/`p+q`: Bach–Miller–Shallit 1986; square roots mod `N` ≡
factoring: Rabin 1979. Floor-difference door: `polyfloor.md` (PR #265). Code:
`public_factor_sum.py`, `floor_difference_cancellation.py`.
