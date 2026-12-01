# Binomial content: the succinct-polynomial route *is* Pollard–Strassen

A clean, branch-closing result: the "succinct polynomial-valuation formulation of
factoring" collapses exactly to the classical `N^{1/4}` box. Verified in
`binomial_content.py` (`all_ok`).

## Two exact public-only observables

**First surviving coefficient.** `B_N(X) = (1+X)^N - 1 - X^N (mod N)`. For `N=pq`,
`q<p`:
```
ord_X B_N = q,     gcd(N, [X^q] B_N) = p.
```
(`k·binom(N,k)=N·binom(N-1,k-1)` with `k` invertible for `1<=k<q` kills those
coefficients mod `N`; Lucas gives `binom(N,q)=p (mod q)`, `=0 (mod p)`, a nonzero
zero-divisor.) Verified 150/150.

**Prefix content.** `C_N(K) = gcd(N, binom(N,1), …, binom(N,K))` is a three-state
comparator `N (K<q) → p (q<=K<p) → 1 (K>=p)`, and satisfies the cancellation
```
C_N(K) = N / gcd(N, K!).
```
Verified 150/150 (identity and the three states).

## Why this closes the branch (Pollard–Strassen)

`C_N(K)=N/gcd(N,K!)` means the smallest `K` with `gcd(N,K!)>1` is the smallest
prime factor `q` (verified 40/40). Computing `gcd(N,K!)` by a product/remainder
tree over `1..K` and locating the gcd jump is **exactly Pollard–Strassen**:
`O(N^{1/4})` bit complexity (the factorial is the block product; the jump
localizes the factor — realized in `fast_comparator.py`). So the binomial /
succinct-polynomial family is the box in disguise. It does **not** beat `N^{1/4}`,
and it is worse than Harvey–Hittmeir `N^{1/5}` and GNFS `L[1/3]` (`2^83`).

## Folding throws away exactly what it needs

Evaluating `B_N(X)` in `R_m=(Z/NZ)[X]/(X^m-1)` stores only `m` coefficients, but
folds the decisive `[X^q]` together with `[X^{q+m}], [X^{q+2m}], …`; the pollution
destroys the factor signal unless `m` exceeds the unknown `q ~ sqrt(N)`. Measured:
folding factors 20/20 at 12 bits, 19/20 at 16, **5/20 at 24, 0/20 at 32–48** — a
compression that discards the coefficient it depends on.

## Verdict

`B_N`, `C_N` are exact public-only factoring observables; the cancellation
`C_N(K)=N/gcd(N,K!)` proves the family is Pollard–Strassen `N^{1/4}`. No route
below the box here. (The spectral/conic/paired decoders from the parallel thread
are on `main` via PR #273 with a Lean audit; the conic `K_N(a)=(p-(a|p))(q-(a|q))`
is the signed-gap torus of `signed_gap_torus.py`, also `N^{1/4}`.) RSA-280 stands.

### Sources
Kummer/Lucas for `binom(pq,q)`; `gcd` of binomial rows and `N/gcd(N,K!)` are
classical; Pollard (1974) / Strassen (1976) `N^{1/4}`. Code: `binomial_content.py`,
`fast_comparator.py`.
