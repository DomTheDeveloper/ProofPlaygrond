# DIST atlas: public-only exclusion certificates and the covering wall

Extends the DIST toolkit (`sawtooth_dist.py`) with exact, public-only
**exclusion certificates** and an **atlas** of them, verified in
`distance_atlas.py` (`all_ok`). This is the "go harder on atlas coverage" result,
with the honest ceiling made precise.

## The certificate (exact, public, O(log N), SAFE)

For positive integers `a,b`, the weighted factor sum `F(q) = a q + b N/q` is
convex with minimum `2 sqrt(abN)`. At any DIVISOR `q`, `F(q)=aq+bp` is an INTEGER
`>= 2 sqrt(abN)`, hence `>= c := ceil(2 sqrt(abN))` (no integer lies in
`[2 sqrt(abN), c)`). Solving `a q^2 - c q + bN < 0` gives the open interval
```
( (c - sqrt D)/(2a),  (c + sqrt D)/(2a) ),    D = c^2 - 4abN,
```
which **contains no divisor of `N`** — a public-only certificate (no secret
factor), computable in `O(log N)`, centered at `q* = sqrt(bN/a)` with width
`~ sqrt(D)/a = O(N^{1/4})`.

**Verified SAFE.** Across 12,894 ranges on known-factor semiprimes: `0` excluded
a true divisor and `0` excluded the secret `q`. The certificate never removes the
answer. Median interval width tracked `N^{1/4}` (8/12/16/20 bits at 40/56/72/88-bit `N`).

## The atlas and its coverage

An atlas over coprime `(a,b)`, `b<=B`, `b<=a<=2b`, places these `O(N^{1/4})`-wide
forbidden intervals across the factor domain `[sqrt(N/2), sqrt N]`. Pairs with
equal product `ab` share `c` and `D` (one `sqrt` serves all), a measured
constant-factor saving. Coverage at a 64-bit `N`:

| atlas bound `B` | intervals | √-calls (shared-ab) | fraction of domain covered |
| ---: | ---: | ---: | ---: |
| 16 | 81 | 81 | 0.16% |
| 64 | 1,261 | 1,227 | 1.17% |
| 256 | 19,949 | 18,652 | 9.15% |
| 1024 | 318,965 | 288,520 | 66.1% |

On an actual 927-bit modulus, 5,023 intervals excluded `2^241` integers of a
`2^462` domain — a `2^-221` fraction — in 64 ms, public arithmetic only.

## The covering wall (why coverage cannot beat the box)

Each interval is `O(N^{1/4})` wide; the domain is `Theta(sqrt N)` wide. Covering a
constant fraction therefore needs `Omega(sqrt N / N^{1/4}) = Omega(N^{1/4})`
disjoint intervals. **This is a covering lower bound, not an optimization we
failed to find** — no choice of tangents, no adaptive overlap, no shared-`ab`
work-sharing changes it (those are constant/log-factor efficiencies). Full
coverage of a 64-bit `N` needs `~2^16 = N^{1/4}` intervals; of RSA-280,
`~2^232`. The atlas excludes genuine regions, but only a vanishing slice with
polynomial work.

## The endgame, and the one open step

Given a region already narrowed **below `N^{1/4}`**, Coppersmith's lattice method
recovers the factor in polynomial time (knowing `q` to within `N^{1/4}` suffices).
So the pipeline is real:
```
narrow q to a sub-N^{1/4} region  --(Coppersmith)-->  factor.
```
But narrowing from the `sqrt N`-wide domain to `N^{1/4}` is exactly the covering
wall above (`N^{1/4}` exclusions) or needs the secret HILO oracle `D`. The only
public narrowing signal (the residue sieve) has non-vanishing density and yields
`O(log)` bits. So DIST eliminates real regions and the lattice finishes a narrow
one — the unsolved middle is obtaining the narrow region for free. RSA-280 stands.

### Sources
Weighted factor sums in generalized Lehman / Harvey–Hittmeir
(arXiv:1608.08766, 2010.05450); Coppersmith, *J. Cryptology* 1997 (factor from
`N^{1/4}` of the bits). Code: `distance_atlas.py` (certificate + atlas + covering
wall + 927-bit demo), building on `sawtooth_dist.py`, `signed_gap_torus.py`.
