# Factoring strategies, sieves, and heuristics

Research notes for `strategies.py`, the end-to-end factorizer layered on the
atlas half-sum sieve. This is the companion to the published tooth search: the
tooth search *certifies* a balanced split inside a promised interval; the
strategies here *find* a full factorization of an arbitrary `N ≥ 2` with no
promise, and record which tool split each composite.

## 1. The engine we start from

The atlas tooth search (`power_fiber_search.py`, `progression_fibers.py`) is
**Fermat's method on the half-sum**. For `N = p·q` with `q < p`, write

```
a = (p + q) / 2     (the half-sum)      d = (p - q) / 2    (the half-gap)
=>  a² - N = d² ,   a perfect square.
```

So `a` is a half-sum of a factorization **iff** `a² − N` is a perfect square.
The engine screens candidate `a` by the quadratic-residue pattern of `a² − N`
modulo small prime squares (`HalfSumIndex`), then runs a survivor-counting
bisection to localize the factor with very few integer square-root tests.

**Why a promise is needed.** The half-sum of the *true* split sits at
`a* − ⌈√N⌉ ≈ (p−q)² / (8√N)`. When `p` and `q` are close this is tiny, so a
scan from `⌈√N⌉` wins immediately. When they are far apart `a*` can be anywhere
up to `≈ N/2`, so the published entry point asks the caller to promise
`lower ≤ q < p ≤ upper`, which bounds the interval. Unbounded and unbalanced
inputs were simply out of scope. The strategies below remove that restriction.

## 2. The quadratic-residue sieve, measured

The screen keeps `a` only when `a² − N` is a square modulo each sieve modulus.
Per **odd** prime `ℓ ∤ N`, the admissible `a` occupy `(ℓ ± 1)/2` of the `ℓ`
residues (half, give or take the tangent class), so each prime roughly halves
the survivors. The default index uses the 24 odd primes `3…97` plus a 2-adic
(mod 32) rule, for a survival density of `≈ 2⁻²⁴` per position.

Measured on the `fermat-gap` challenges (scanning 32 768 half-sums just above
`⌈√N⌉`):

| input          | positions scanned | survivors | reduction |
| -------------- | -----------------: | --------: | --------: |
| 64-bit         |             32 768 |         1 |  32 768× |
| 80-bit         |             32 768 |         1 |  32 768× |
| 96-bit         |             32 768 |         1 |  32 768× |
| 120-bit        |             32 768 |         1 |  32 768× |

The only survivor is the true half-sum: the sieve turns an `O(gap)` scan into a
**single** integer square-root test. This is the core asset the heuristics
reuse.

## 3. Strategies added

Each is standard, exact, and verified; every returned factor is checked by
exact division before it is reported.

### Trial division + perfect-power + primality (structure first)
- `trial_division(n, bound)` strips primes below `bound` (the published profile
  only looked through 199).
- `perfect_power(n)` detects `n = m^k` by integer `e`-th roots for
  `e = ⌊log₂ n⌋ … 2`; essential so a prime power is not handed to a split
  routine that assumes two coprime factors.
- `is_probable_prime(n)` is Miller–Rabin on the first 12 primes — a **proof**
  for `n < 3.317 × 10²⁴` (Sorenson–Webster), a strong probable-prime test above
  it. `prime_certainty` records `"proven"` vs `"probable"` per factor.

### Fermat sieve, auto-bounded (`fermat_sieve`) — *balanced split, reuses the atlas sieve*
Scans half-sums upward from `⌈√N⌉` through the published `HalfSumIndex`, with
no bounds promise: it simply starts at the smallest feasible half-sum and tests
the sieve survivors. For close factors it ends in one square test at any size —
a **256-bit** balanced semiprime (consecutive primes) factors in ~5 ms.

### Lehman's method (`lehman`) — *one factor near a rational multiple of the other, reuses the sieve*
Fermat on `k·N`: for multipliers `k = 1, 2, …` test `a` near `√(4kN)` for
`a² − 4kN = b²`, giving `gcd(a ± b, N)` ([Lehman 1974]). A factor pair with
`p/q ≈ k₂/k₁` is caught at `k ≈ k₁k₂`. The per-`k` window has width
`N^{1/6}/(4√k)` ([Harvey–Hittmeir, arXiv:2006.16729]); windows wider than a
threshold are screened by the **odd-prime** QR sieve (the dyadic rule is
dropped because `4kN` is even), narrow ones are scanned directly. Trial
division to `N^{1/3}` must precede it (its completeness guarantee assumes no
factor below `N^{1/3}`), and the multiplier budget is capped — beyond
`N^{1/3}` the method cannot help, so an uncapped loop would run away on large
unbalanced inputs.

### Pollard rho, Brent variant (`pollard_rho`) — *generic small factor*
Iterates `x ← x² + c (mod N)` with Brent cycle detection and batched gcds,
expected `O(f^{1/2})` for the least nontrivial factor `f` (`O(N^{1/4})` worst
case) ([Pollard 1975], [Brent 1980]). The workhorse for unbalanced inputs: it
finds a 40-bit factor of a 105-bit product in ~0.4 s regardless of the
cofactor's size, where Fermat and Lehman cannot reach.

### Pollard p−1, two stage (`pollard_pm1`) — *smooth `p−1`*
Stage 1 raises a base to every prime power `≤ B1`; stage 2 extends by one
prime in `(B1, B2]` via cached gap powers ([Pollard 1974], stage-2
continuation per [Montgomery–Kruppa]). Finds `p` when `p − 1` is `B1`-smooth
(or `B1`-smooth bar one prime up to `B2`). Rule of thumb used: `B2 ≈ 50–100·B1`.

## 4. The dispatcher, and what measuring it taught us

`factor(n)` strips trivial structure, then splits each composite cofactor with
an **escalating ladder**: cheap probes first, heavier budgets only on failure.

```
fermat(2 blocks) → rho(2¹⁶) → p−1(B1=2¹⁰) → rho(2²¹) → p−1(B1=2¹⁶)
   → lehman(≤2¹⁵) → fermat(big) → rho(2²⁴) → p−1(deep)
```

The first draft used a **flat** order (`fermat → p−1 → rho → lehman`) with a
single large `p−1` bound and an uncapped Lehman. Benchmarking exposed two
faults that are invisible without measurement:

1. a large `p−1` ran eagerly on every hard input before cheap `rho` got a turn;
2. Lehman's default `max_k = N^{1/3}` ran away on large unbalanced inputs.

Fixing both (ladder + Lehman cap) cut the suite from **36.1 s to 0.65 s — a 55×
speedup — with all 34 challenges still solved correctly.** The lesson baked into
the ladder: route each factor *size/shape* to the cheapest rung that can reach
it, and bound every rung.

## 5. Benchmark snapshot

`challenges.txt` holds 34 inputs (edge, prime powers, balanced 32–257 bit,
sized-gap Fermat, unbalanced/rational, small-factor, smooth-`p−1`, and
multi-factor). `bench_challenges.py` records time, winning method, sieve/search
work, and correctness. Representative run (`challenges-benchmark.json`, Xeon
@2.1 GHz, CPython 3.13):

| category     | solved | mean time |
| ------------ | -----: | --------: |
| edge/power   |    7/7 |  < 2.5 ms |
| balanced     |    9/9 |  ~5 ms (incl. 257-bit) |
| fermat-gap   |    4/4 |  ~4 ms |
| lehman       |    5/5 |  ~8 ms (rho wins the ratio cases) |
| rho          |    5/5 |  ~110 ms |
| pm1          |    2/2 |  ~36 ms |
| multi        |    2/2 |  ~11 ms |

All 34 solved, all factors verified. The balanced column is the headline: the
atlas sieve factors arbitrarily large *balanced* semiprimes in one square test.

## 6. Research roadmap — further sieves/strategies worth adding

Ordered by expected payoff for this repo's input sizes:

- **SQUFOF** (Shanks' square forms). `O(N^{1/4})`, tiny constants, pure integer
  arithmetic — ideal for the 60–100 bit unbalanced range where rho spends the
  most time. The standard companion to rho below ~2⁶⁰; needs a multiplier
  table to avoid bad `N`.
- **Williams p+1.** Lucas-sequence analogue of `p−1`; catches `p` with smooth
  `p + 1`, a case `p−1` misses. Cheap to add beside `pollard_pm1`.
- **Extend the progression prefix by CRT.** The tooth search already joins the
  2-adic and `3,5,7,11`-square rules into arithmetic progressions; adding `13²`
  (and raising `max_lanes`) widens the stride and cuts cells scanned. Quantify
  the lane-count vs cells trade-off on the balanced cohort.
- **Larger sieve prime set.** Push the screen past 97 (e.g. to 251): each added
  prime ~halves survivors, at the cost of per-block setup. Worth it only when
  the scan interval is long (large deliberate gaps); make the prime set a
  measured knob.
- **Montgomery multiplication** for the rho/p−1 inner loops — removes the
  division in each modular multiply; a constant-factor win that matters for the
  2²⁴-iteration rungs.
- **ECM (Lenstra).** The right tool for a medium factor (30–40 digits) of a
  large cofactor, where rho is too slow and `p−1`/`p+1` need luck. Heavier to
  implement well (stage-2, Montgomery curves) — a larger project.
- **Self-initializing quadratic sieve (SIQS).** The asymptotically right method
  for genuinely hard balanced semiprimes past the Fermat regime; a major
  addition, listed for completeness.

## References

- R. S. Lehman, *Factoring large integers*, Math. Comp. 28 (1974).
- J. M. Pollard, *A Monte Carlo method for factorization*, BIT 15 (1975);
  *Theorems on factorization and primality testing*, Proc. Camb. Phil. Soc. 76 (1974).
- R. P. Brent, *An improved Monte Carlo factorization algorithm*, BIT 20 (1980).
- P. L. Montgomery & A. Kruppa, *Improved stage 2 to P±1 factoring algorithms* (2008).
- D. Harvey & M. Hittmeir, *A time-space tradeoff for Lehman's method*,
  arXiv:2006.16729 — the `N^{1/6}/(4√k)` window.
- J. Sorenson & J. Webster, *Strong pseudoprimes to twelve prime bases* (2015) —
  the deterministic Miller–Rabin bound.
