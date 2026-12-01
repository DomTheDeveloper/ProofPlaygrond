# Methods mined from our own papers and Lean developments

Three deterministic methods added to the Python solver, each inferred from this
repository's own write-ups (`sawtooth-search/FORMULAS.md`) and Lean projects rather
than borrowed from an external tool. The honesty bar is the same as everywhere else:
each is exact (every split is checked `p*q == N`), each states the regime where it is
actually fast, and none threatens a balanced RSA modulus. Where a method's fast
regime does not cover an unpromised N it is run as a cheap, bounded probe or kept as a
standalone capability, not sold as a general factorizer.

All three are covered by `check_mined_techniques.py` (19 exact assertions:
divisor sums vs brute force, 2-adic roots vs a full residue scan, LLL vs the lattice
determinant invariant, Coppersmith vs the planted prime).

## 1. σ-hyperbola factor sum — `exact_sum.py`

**Source.** `FORMULAS.md` §7 (the weighted hyperbola lattice count gives
`σ(N) = A(N) − A(N−1) = 1 + p + q + N`) and §16 (the arithmetic-function identities
`σ(N) = 1+p+q+N`, `φ(N) = (p−1)(q−1) = N − S + 1`, and
`J₂(N) = (p²−1)(q²−1) = N² − (p²+q²) + 1` with `p²+q² = S² − 2N`).

**What it does.** Reads the factor sum `S = p + q` of a distinct-prime semiprime
*exactly* from `σ(N)` — computed by the hyperbola method in `O(√N)` — then hands `S`
to the shared missing-sum decoder `D = S² − 4N` to recover `p, q`. It never tests a
trial divisor: it is a genuinely different *read* of the factorization from a
divisor-sum.

**Reach, honestly.** `O(√N)` is exponential in `log N`, the same wall as trial
division, so this does not reach a cryptographic modulus and is **not** wired into the
hot `factor_integer` pipeline (trial division already dominates that regime). It is
kept as a standalone exact factorizer for small/medium `N`, a clean paper-grounded
cross-check of `S`, and the computable form of the three identities
(`verify_identities`).

## 2. 2-adic square-root-class midpoint — `dyadic_midpoint.py`

**Source.** `lean/projects/factor-midpoint-search/FactorMidpointSearch.lean`
(Steinfeld–Zheng / Hittmeir). Validated against that project's worked examples
`703697 = 503·1399` and `1062319 = 521·2039`.

**What it does.** For `N = p·q` the midpoint `a = (p+q)/2` and half-gap `d = (p−q)/2`
satisfy `a² = N + d²`. Writing `d = 2^t·u`, we get `a² ≡ N (mod 2^{2t})`, so `a` lies
in one of the ≤ 4 square-root classes of `N` mod `2^{2t}`. Enumerating `t` and lifting
those roots one bit at a time jumps straight to `O(bits)` residue classes instead of
scanning the half-sum interval. Every hit is verified by `a² − d² = N`. This strictly
generalizes Fermat (the `t = 0`, `a ≈ √N` case).

**Reach, honestly.** Polynomial time whenever the **odd part** of `p±q` is small
(≤ ~`N^{1/4}` times a polynomial). A generic balanced key has `|p−q| ~ √N` with a
large odd part, so this is a *special-case catcher*, not a general factorizer. It is
cheap, so it is wired into `factor_portfolio` as an early stage right after Fermat
(`dyadic_rounds`, `dyadic_blocks`; default `32`/`256`, strong `96`/`4096`) and adds
negligible time to the abstain path (measured ~0 s inside a 2.3 s 256-bit abstain).
`solve()` picks it up through the portfolio.

## 3. Known-high-bits univariate Coppersmith — `coppersmith.py`

**Source.** `lean/projects/factor-ratio-bounds/FactorRatioBounds.lean` (the
ratio-centre → factor-approximation bound) and `FORMULAS.md` §12 (the LLL/Coppersmith
window). Howgrave-Graham formulation, exact-arithmetic LLL over `Fraction`, integer
roots isolated exactly with SymPy's rational-root routine bounded by the known `X`.

**What it does.** Given a divisor `p` of `N` known to within an additive `X` (its top
~half bits), it recovers `p` in polynomial time: build the lattice of shifted
polynomials `N^{m−i} f(x)^i` and `x^j f(x)^m` for `f(x) = approx + x`, LLL-reduce so a
short vector is an integer polynomial `H` with `H(x₀) = 0` over ℤ, and read off
`x₀ = p − approx`. Measured recovery of a planted prime from its top bits across
24–40-bit factors with the unknown tail up to ≈ `N^{1/4}` (the classic partial-key
attack), each in well under a second to a few seconds.

**Reach, honestly.** Polynomial time **given** the prefix. Deriving that prefix from
`N` alone is the hard part — the ratio-centre schedule in `factor-ratio-bounds` is
exponential to cover an unpromised balanced `N` — so this is **not** an N-only
pipeline stage. It is exposed as a standalone partial-information capability
(`coppersmith_high_bits(N, approx, X)`, `factor_known_high_bits(N, high, bits)`, and a
CLI), for the setting where side information or a verified ratio centre supplies the
top bits.

---

### Not (yet) added, from the same mining pass

Ranked candidates that were surveyed but held back, with the honest reason:

- **Hiary `N^{1/3}` window.** Promising, but the exact quadratic form needs to be
  pinned to the Lean statement before claiming it; deferred rather than shipped
  half-verified.
- **Sharp factor box + harmonic centres.** A localization refinement for the existing
  progression / missing-sum search; worth doing as a bound tightening, not a new stage.
- **Regulator / class-number and the `K=0` candidate-location cell.** Deeper number
  theory; research-grade, not a near-term solver win.
- **Lehmer–Lehmer / Cornacchia form gcd.** Ties to the Eisenstein `−3`-norm forms
  already in the atlas observation layer; a natural follow-up there.
