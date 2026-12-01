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

### ECM, Lenstra's elliptic curve method (`ecm.py`) — *a varying group order*
Pollard `p−1` and `p+1` each bet on one fixed group order; **ECM works in the
group of an elliptic curve over `𝔽_p`, whose order `p+1−a_p` varies with the
curve**, so it retries curves until one order is smooth ([Lenstra 1987]).
Montgomery-curve XZ arithmetic, Suyama parametrization, stage 1 + a simple
stage 2, raced over curves. Its cost is set by the size of the **smallest**
factor (`L_p[1/2,√2]`), not by `N`, making it the backend for a medium factor in
a large cofactor — the stage the challenge report flagged as the priority.
Measured (`bench_ecm.py`): it reliably splits medium-factor semiprimes at every
size tested, finding a 40-bit factor in a 150-bit `N` in one curve. Honest
finding: in **pure Python** its constant factors keep it slower than this repo's
Brent rho up to ~44-bit factors; its asymptotic edge over rho's `O(√p)` appears
at larger factors, and the real speed needs native big-integer arithmetic
(C + GMP, which the roadmap notes and which is unavailable in this environment).
It does **not** reach a balanced RSA factor — that smallest factor is `≈√N`.

### SQUFOF (`squfof.py`) — *a different equation: square forms on a cycle*
Shanks' square forms factorization does **not** scan a half-sum. It walks the
principal cycle of binary quadratic forms of discriminant `k·N` (the continued
fraction of `√(k·N)`) until it meets a **square form** `Q = r²` at an even step,
then reverse-walks to the cycle's symmetry point where `gcd(N, Q)` splits `N`
([Shanks]; analysis [Gower–Wagstaff 2008]). `O(N^{1/4})` with tiny per-step cost
and pure integer arithmetic, racing the multipliers `{1,3,5,7,11,…,1155}`.
Measured crossover: in pure Python, Brent's rho is a little faster for `N ≲ 2⁷²`
and SQUFOF becomes competitive-to-faster around `2⁷⁶–2⁸⁸` (e.g. 80-bit balanced:
~0.12 s vs rho ~0.40 s). It is the ladder's chosen splitter in its band
(76–140 bit), and the headline win of the C port below.

### Hart's one-line (`hart_olf`) — *multiplier-indexed, a different search shape*
For `k = 1, 2, …` take the single candidate `s = ⌈√(kN)⌉` and test `s² − kN`
for a square ([Hart 2012]). One candidate per multiplier instead of a scan of
`a` for fixed `k`. When a small `k` makes `kN` just below a square (factors near
a rational ratio) it wins outright: in the method benchmark it splits a 64-bit
rational-ratio semiprime in **0.02 ms vs rho's 18.8 ms**.

### Euler's method (`generalized.euler_factor`) — *the sum equation `N = a²+b²`*
A genuinely different form: instead of a *difference* of squares, use two
distinct representations `N = a² + b² = c² + d²` (which exist for a product of
two primes `≡ 1 mod 4`). Then `(ad−bc)(ad+bc) = N(d²−b²) ≡ 0 (mod N)`, so a gcd
splits `N`. Representations are found by the general scan on `R(a) = N − a²`.
`O(√N)` (not a speed win over Fermat), included to demonstrate the sum form.
This is the norm form of the Gaussian integers `ℤ[i]` (degree 2).

### Eisenstein's method (`generalized.eisenstein_factor`) — *the cubic form `N = a²+ab+b²`*
The degree-3 sibling of Euler. Since `x³ − y³ = (x−y)(x² + xy + y²)`, the
quadratic factor `a² + ab + b²` is the **norm form of the Eisenstein integers
`ℤ[ω]`** (`ω` a primitive cube root of unity). A prime `p ≡ 1 (mod 3)` splits in
`ℤ[ω]` with an essentially unique `p = a²+ab+b²`, so a product of two such primes
has several representations and two distinct ones split `N` — via the coordinates
of `α·γ̄` in `ℤ[ω]`, exactly Euler's idea moved from `ℤ[i]` to `ℤ[ω]`.
Representations come from the general scan on `R(a) = 4N − 3a²` (since
`(2b+a)² = 4N − 3a²`). This connects directly to the atlas's existing `−3`
Eisenstein observation. Verified on 200/200 products of two primes `≡ 1 mod 3`.

### Quadratic Sieve (`quadratic_sieve.py`) — *the sub-exponential tier*
The capstone, and the first method here whose cost is sub-exponential in `N`
(`L_N[1/2,1]`) rather than exponential in a factor size or tied to a factor
shape. It builds a congruence of squares from **many** smooth relations:
sieve `Q(x) = (x+⌈√(kN)⌉)² − kN` over an interval, keep the `x` where `Q(x)` is
smooth over a factor base (primes with `(kN|p)=1`, roots by Tonelli–Shanks, found
by log-threshold sieving then exact trial division), collect more relations than
factor-base primes, and take a GF(2) null-space dependency so a *product* of the
`Q(x)` is a perfect square — giving `x² ≡ y² (mod N)` and `gcd(x−y,N)`. Includes
a Knuth–Schroeppel multiplier. **It factors balanced semiprimes nothing else here
can**: measured in pure Python, ~1.4 s at 96-bit, ~5 s at 112-bit, ~21 s at
128-bit (balanced, random gap — where rho/SQUFOF/ECM are all out of reach). Honest
ceiling: single-polynomial QS in pure Python is impractical past ~145 bit (it
guards and declines there); SIQS/MPQS and native code go to ~100 digits, and the
Number Field Sieve beyond — RSA-280 and up remain untouched.

### CFRAC, the continued-fraction method (`cfrac.py`) — *the recurrence sieve*
A genuinely different member of the congruence-of-squares family: no interval,
no polynomial. It walks the continued fraction of `√N` by the recurrence
`P_{i+1}=a_iQ_i−P_i`, `Q_{i+1}=(N−P_{i+1}²)/Q_i`, `a_{i+1}=⌊(⌊√N⌋+P_{i+1})/Q_{i+1}⌋`,
whose convergent numerators satisfy the exact identity
`h_{i-1}² ≡ (−1)^i Q_i (mod N)` with `|Q_i| < 2√N` — so every step yields a
*small* residue for free. Smooth residues → GF(2) dependency → `x²≡y² (mod N)`.
This was the champion method before QS (Morrison–Brillhart factored F₇ with it);
QS/SIQS beat it by producing small residues more cheaply, but CFRAC is the clean
"recurrence" answer and a distinct sub-exponential sieve. It carries the
**large-prime** variation (Tier A #3, `large_prime=True`): partial relations with
one leftover prime recombine into full ones, ~2× fewer steps and reaching
110–128 bit. The CF identity and factoring are checked in `check_strategies.py`.
Pure Python: ~1.5 s at 96-bit.

### MPQS, multiple-polynomial QS (`mpqs.py`) — *keeps the sieved values small*
Single-polynomial QS pays for one polynomial whose values grow with `|x|`, so it
cannot widen the interval cheaply. MPQS switches among many polynomials
`g(x)=(Ax+B)²−N` with `A≈√(2N)/M` and `B²≡N (mod A)`, so `|g(x)/A| ≈ M√(N/2)`
stays small across the whole interval and each polynomial yields relations
densely ([Silverman 1987]). Since `A` is a product of factor-base primes,
`(Ax+B)² ≡ A·q(x) (mod N)` is smooth when `q(x)=Ax²+2Bx+C` is, and the
discriminant of `q` is a constant `4N` so every polynomial reuses the same
`√N mod p` roots. It extends the reach to ~140-bit balanced in pure Python
(~49 s) and is the dispatcher's final sub-exponential rung. In pure Python the
per-polynomial overhead makes it only comparable to single-poly QS at these
sizes; its advantage widens with `N` and in native code (and further with the
self-initializing variant, SIQS — see the roadmap).

## 3b. The general method behind all of them

Fermat, Lehman, Hart and Euler are one template — a **congruence of squares from
a screened quadratic relation** (`generalized.py`):

> pick a parameter `t` and a quadratic `R(t) = A·t² + B·t + C` whose being a
> perfect square exposes a factorization; **screen** `t` by requiring `R(t)` to
> be a quadratic residue modulo small moduli (sound — a real square is a QR
> everywhere); **test** only the survivors with one exact integer `√`.

`screened_square_scan(A, B, C, …)` is that engine (reusing the atlas
`square_table` for QR flags and a small CRT wheel for the stride). The instances:

| equation | `(A,B,C)` / structure | solver |
| --- | --- | --- |
| difference `t²−N` | `(1,0,−N)`, `t` near `√N` | Fermat (`fermat_sieve` / `fermat_scan`) |
| multiplier `t²−kN` | `(1,0,−kN)`, family over `k` | Lehman |
| sum `N−t²` (ℤ[i] norm) | `(−1,0,N)`, two reps | Euler |
| cubic `4N−3t²` (ℤ[ω] norm) | `(−3,0,4N)`, two reps | Eisenstein |
| one-line | `s=⌈√(kN)⌉` per `k` | Hart |
| square forms | CF cycle of `√(kN)` | SQUFOF |
| k-th powers | `R(t)` a perfect `k`-th power | `kth_power_residue_scan` |

The production `HalfSumIndex` is the heavily optimized specialization of this
template to `R(t)=t²−N`, with the admissible residues precompiled into periodic
bitmasks. "Different equations" are just different `(A,B,C)` — or the form-cycle
walk, which escapes the scan structure entirely. The **Quadratic Sieve** is the
template's conclusion: rather than demand that one `R(x)` be a square, it collects
many *smooth* `R(x)` and multiplies a GF(2)-chosen subset into a square — the step
that turns a `√N`-exponential search into a sub-exponential one.

## 4. The dispatcher, and what measuring it taught us

`factor(n)` strips trivial structure, then splits each composite cofactor with
an **escalating ladder**: cheap probes first, heavier budgets only on failure.

```
fermat(2 blocks) → rho(2¹⁶) → p−1(B1=2¹⁰) → squfof(2²², 76–140 bit)
   → rho(2²¹) → p−1(B1=2¹⁶) → hart(2¹⁶) → lehman(≤2¹⁵)
   → fermat(big) → rho(2²⁴) → p−1(deep)
```

SQUFOF is band-gated (it is `O(N^{1/4})`, so outside ~`2⁷⁶–2¹⁴⁰` the ladder
leaves small factors to the earlier rho rung and huge inputs to the Fermat
sieve). Hart and Lehman sit late as cheap catches for rational-ratio factors.

The first draft used a **flat** order (`fermat → p−1 → rho → lehman`) with a
single large `p−1` bound and an uncapped Lehman. Benchmarking exposed two
faults that are invisible without measurement:

1. a large `p−1` ran eagerly on every hard input before cheap `rho` got a turn;
2. Lehman's default `max_k = N^{1/3}` ran away on large unbalanced inputs.

Fixing both (ladder + Lehman cap) cut the suite from **36.1 s to 0.65 s — a 55×
speedup — with all 34 challenges still solved correctly.** The lesson baked into
the ladder: route each factor *size/shape* to the cheapest rung that can reach
it, and bound every rung.

## 5. Benchmark snapshots

**Integrated dispatcher** — `challenges.txt` holds 38 inputs (edge, prime
powers, balanced 32–257 bit, sized-gap Fermat, unbalanced/rational,
small-factor, **SQUFOF-band balanced 76–88 bit**, smooth-`p−1`, multi-factor).
`bench_challenges.py` records time, winning method, work, and correctness
(`challenges-benchmark.json`, Xeon @2.1 GHz, CPython 3.13). All 38 solved and
verified; balanced giants fall to the Fermat sieve in one square test, and the
76–88 bit SQUFOF-band cases are won by `squfof` (~0.3–1.3 s each).

**Per-equation head-to-head** — `bench_methods.py` pits the solvers on cohorts
tuned to each niche (`methods-benchmark.json`). Highlights:

| cohort | result |
| --- | --- |
| balanced, random gap | SQUFOF ≈ rho; SQUFOF competitive from ~2⁷⁶ up |
| two primes `≡1 mod 4` | Euler solves via the sum equation (rho/Fermat faster) |
| factor near rational ratio | **Hart/Lehman beat rho 100–900×** (0.02 ms vs 18.8 ms at 64-bit) |

The lesson: no single equation wins everywhere — matching the *shape* of the
factorization to the right equation is the whole game.

**Native C port** — `c/atlasfactor` (Montgomery rho + SQUFOF, `N < 2⁶³`) is
**8–26× faster than the Python `factor()`** on identical inputs (growing with
size), with pure kernel times of 4–770 µs; 300/300 factorizations agree with the
Python reference. See [c/README.md](c/README.md).

## 6. Research roadmap — further sieves/strategies worth adding

Done since the first draft: **SQUFOF** (`squfof.py`), **Hart's one-line** and
**Euler's sum form** (`generalized.py`), the **general scan** abstraction, and
**Montgomery multiplication** in the C port. Still open, by expected payoff:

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
- **GMP-backed C** for the bignum range (`N ≥ 2⁶³`), so the native port also
  covers the balanced 128–256 bit atlas challenges the word-size build skips.
- **ECM (Lenstra) — done** (`ecm.py`, wired into the ladder and benchmarked in
  `bench_ecm.py`). Finds medium factors via varying curve group orders; in pure
  Python it trails rho below ~44-bit factors and needs native bignum (C+GMP) to
  show its asymptotic edge. Still open: a GMP build (blocked here only by missing
  `libgmp-dev` headers) and stage-2 improvements (Montgomery's PRAC, FFT
  continuation).
- **Quadratic Sieve and MPQS — done** (`quadratic_sieve.py` single-polynomial,
  `mpqs.py` multiple-polynomial, both in the ladder and benchmarked). Factor
  balanced semiprimes to ~128 bit (QS) / ~140 bit (MPQS) in pure Python. Still
  open: **SIQS** (self-initializing — share one expensive `A` across `2^{k-1}`
  cheap `B` values via Gray-code root updates, the standard further speedup
  toward ~100 digits), **block-Lanczos** linear algebra for large factor bases,
  and a **large-prime** (partial-relation) variation. Beyond that is the
  **Number Field Sieve** (the only method that reaches RSA-sized balanced moduli,
  and a major project of its own).

## 6a. The path to higher bits — what a "breakthrough" can and cannot mean

Where we are: pure-Python MPQS factors balanced semiprimes to ~140 bit (~42
digits); the C/GMP port extends the medium-factor/ECM range. The honest ways to
go meaningfully higher split into reachable engineering, one asymptotically
better algorithm, and a hard barrier. Expected ceilings are stated so "higher
bits" is not open-ended.

**Tier A — reachable now, no new mathematics (extends the ceiling).** In rough
priority / payoff order:

1. **SIQS (self-initializing QS) — done** (`siqs.py`, now the dispatcher's final
   sub-exponential rung). Shares one leading coefficient `A` across the
   `2^{s-1}` sign-choices of `B = Σ ε_l B_l`, walked in Gray-code order so each
   switch is `B → B ± 2 B_j` and every factor-base root updates in `O(1)`
   (`soln −= a_inv_p·Δ (mod p)`); the incremental roots are self-checked against
   a from-scratch recompute. Correct and verified; factors balanced semiprimes
   through 128-bit (~17 s) in pure Python, tracking MPQS here because the Python
   sieve loop dominates — the `O(1)`-vs-`O(|FB|)` switch win is a native-code
   effect. Ceiling in a strong C build: **~100 digits (~330 bit)**.
2. **Sparse linear algebra: block Lanczos / block Wiedemann.** Gaussian
   elimination is `O(n³)` and dense; past ~60 digits the matrix step dominates
   and must become `O(n²·density)` over GF(2). Required to use a large factor
   base at all. This is the gate to everything past ~200 bit.
3. **Large-prime variation (1LP) — done on CFRAC** (`cfrac.py`,
   `large_prime=True`). Residues smooth but for one leftover prime `P` are kept
   as partials; two partials sharing `P` multiply into a full relation (its `P²`
   is even, invisible to the GF(2) parity). Measured ~2× fewer CF steps and it
   extends CFRAC's reach (110-bit where plain CFRAC fails the step budget).
   **1LP is now also in SIQS** (`siqs.py`, `large_prime=True`, default), where
   the payoff is larger: measured **2.5–3.4× faster** (128-bit 21 s → 8.4 s,
   96-bit 1.86 s → 0.54 s). Still open: 2LP/3LP with union-find cycle-finding.
4. **Native code + parallelism.** Sieving and per-polynomial work are
   embarrassingly parallel; the existing C/GMP infra is the lever. Multi-core +
   SIMD bucket sieving is how SIQS reaches its ceiling in wall-clock.
5. **ECM as a pre-stage + stage-2 (PRAC chains, Brent–Suyama FFT continuation).**
   Always run ECM first to pull medium factors before the sieve; this is the
   standard pipeline and makes unbalanced/partially-smooth inputs cheap.

**Tier B — the asymptotically better algorithm (the real high-bit method).**

6. **The (General) Number Field Sieve.** `L_N[1/3]` vs the sieve family's
   `L_N[1/2]` — the only classical method that scales to the RSA-challenge range.
   A major multi-component project (polynomial selection, rational + algebraic
   factor bases, lattice sieving, sparse linear algebra, the number-field square
   root). Honest ceiling: a from-scratch GNFS reaching **~120–150 digits** is a
   serious but finite goal; the **public record is RSA-250 (829 bit, ~2700 CPU
   core-years, 2020)** with cluster tools (CADO-NFS). Reaching records needs
   that compute, not just the code.

**Tier C — the barrier (what "breakthrough" cannot mean here).** Beyond ~830 bit
no one has factored a balanced RSA modulus classically; **RSA-280 (928 bit) is
already past the record**, and RSA-1024/2048 are far beyond. Beating GNFS's
`L[1/3]`, or polynomial-time factoring, is a famous open problem with no known
classical route. This repository's residue/localization machinery (the atlas
sieve, the sawtooth locator, rounded hints) is — as §9, §10, §11 establish — a
constant-factor filter or a conditional-on-a-hint decoder that bottoms at the
same wall; it cannot become the breakthrough without an independent structural
result it does not supply. The only known polynomial algorithm is **Shor's on a
fault-tolerant quantum computer** (thousands of logical qubits for RSA-2048),
which is not a classical next step.

**Where this repo's assets plug in.** The atlas residue/progression sieve is a
sound, cheap **pre-filter** on sieve candidates (a constant-factor win, now
measured); ECM is the **pre-stage**; the C/GMP port is the **native backend** for
SIQS. The two methodological filters from the candidate-location review are the
research hygiene for any new idea: (2) it must improve a *measurable* property,
not merely be factoring-equivalent, and (3) any ranking/localization must compute
its constraints from `N` alone — a claim that silently uses the factors is dead.

**Concrete next build:** SIQS (item 1) on top of `mpqs.py`, then block Lanczos
(item 2) and a large-prime variation (item 3); porting SIQS into the C/GMP
backend (item 4) is what turns the ~330-bit ceiling into wall-clock reality.

## 7. Native-code port (C), and "is anything faster than C?"

`c/atlasfactor.c` ports the hot kernels (Pollard rho, SQUFOF) to C for word-size
inputs (`N < 2⁶³`), using **Montgomery multiplication** — the practical speed
ceiling without GMP. Identical-input comparison vs the Python `factor()`:

| factor bits | Python | C | speedup |
| ----------: | -----: | -: | ------: |
| 32 | 1.5 ms | 0.17 ms | ~9× |
| 48 | 3.2 ms | 0.28 ms | ~11× |
| 62 | 16.8 ms | 0.65 ms | ~26× |

What the exercise settled:

- **C vs Go:** within ~1.5–3×; essentially all of the gain over Python is
  *leaving the interpreter*, not the language. (A Go port was prototyped and
  dropped in favour of C once that was clear.)
- **Faster than naive C?** By technique, not language: **Montgomery reduction**
  replaces the division in `a·b mod n` with a multiply + shift, which is why the
  rho inner loop here beats a `%`-based loop. The next lever is **algorithms**
  (ECM, SIQS), not instruction tuning.
- **Hand assembly?** Unnecessary. For the bignum range this port excludes, **GMP
  already ships hand-tuned per-CPU assembly**, so "C + GMP" *is* the assembly
  route; writing it by hand buys a small constant at large maintenance cost.

## 8. Going higher: degree, norm forms, cyclotomy — and why not tetration

"Why only squares? Why not `t³`, `t⁴`, or a hyperoperation `t↑↑2 = t^t`?" The
honest map of what the exponent buys has **two axes**, and one hard wall.

**Axis 1 — degree of the relation / norm form.** The square sieve generalizes:
a genuine `k`-th power is a `k`-th-power residue mod every prime, and mod `p` the
`k`-th powers form a subgroup of index `gcd(k, p−1)`, so the screen gets *denser*
with `k` (`kth_power_residue_scan` realizes this). But for *factoring*, the
useful higher-degree object is not a bare `k`-th power — it is a **norm form of a
number field**, because norms are multiplicative (`N(αβ)=N(α)N(β)`), which is
what lets a gcd peel off a factor:

| degree | ring | norm form | method |
| ---: | --- | --- | --- |
| 2 | `ℤ[i]` | `a²+b²` | Euler (two reps) |
| 3 | `ℤ[ω]` | `a²+ab+b²` | **Eisenstein (two reps)** — implemented |
| `d` | `ℤ[θ]`, `f(θ)=0`, `deg f = d` | `Res(f, ·)` | **Number Field Sieve** |

So "why not higher degree" is exactly the history of factoring: Fermat/QS work
with degree-2 forms; the **General Number Field Sieve picks a degree `d ≈ (3·log
N / log log N)^{1/3}`** polynomial precisely because a higher-degree field gives
smaller norms and better smoothness, hence the best known asymptotic complexity.
It is not a drop-in exponent swap: it needs rings of integers, ideal
factorization, two factor bases, and a linear-algebra step. That is the real
"`t³, t⁴, …`" generalization, and it is a large project (listed in §6).

**Axis 2 — the group-order methods (`p±1`, cyclotomic, ECM).** Pollard `p−1`
works because `|𝔽_p^*| = p−1`; Williams `p+1` uses an order dividing `p+1`. These
are the `Φ₁(p)=p−1` and `Φ₂(p)=p+1` cases of a **cyclotomic hierarchy**: higher
cyclotomic polynomials `Φ₃(p)=p²+p+1`, `Φ₄(p)=p²+1`, `Φ₆(p)=p²−p+1`, … give
methods that split `p` when the corresponding value is smooth (they live in the
degree-2/3 field extensions — and `Φ₃`, `Φ₆` are exactly the Eisenstein world,
`Φ₄` the Gaussian world). The escape from *fixed* cyclotomic forms is **ECM**: an
elliptic curve over `𝔽_p` has order `p+1−a_p` that *varies with the curve*, so you
retry curves until one order is smooth — the right tool for a medium factor, now
implemented in `ecm.py`.

**The wall — hyperoperations.** `t^t` (tetration, rank 4) and above have **no
factoring analogue**, and it is worth being precise about why. Every method above
rests on an *algebraic identity that exposes a factor*: `x²−y²=(x−y)(x+y)`,
`xᵏ−yᵏ=(x−y)(…)`, multiplicative norms, or a group order that is a *polynomial*
in `p`. Tetration has none: there is no identity factoring `a↑↑2 − b↑↑2`, and no
group whose order is a tower in `p`. Modular exponentiation (rank 3, `a^e mod N`)
already *is* the computational engine of `p±1`, Lucas/`p+1`, and ECM — that is
where the hyperoperation ladder pays off in factoring, and it stops at rank 3.
The repo's `hyper_mod` (ranks 2–5) is therefore the right tool for *public
digit/feature residues*, not for a recovery relation. So: higher **degree** →
NFS (real, hard, worth it); higher **rank/hyperoperation** → a genuine dead end,
for a concrete structural reason, not a lack of effort.

## 8b. Toy SNFS — the number-field mechanism, demonstrated (`toy_snfs.py`)

The bottom row of §8's table, made concrete. For a **special-form** modulus
`N = b^k − c` (`c = b^k − N` small), polynomial selection is free: with
`m = b^(k/d)`, `f(x) = x^d − c` has `f(m) = b^k − c = N ≡ 0 (mod N)` and tiny
coefficients — that *is* what "special" means. `toy_snfs.py` runs the full NFS
congruence of squares on this, exercising every part:

- **two norms** per coprime `(a,b)` — rational `a − b·m`, algebraic
  `a^d − c·b^d = Res(f, a − b·x)` — and a relation is a pair with **both** smooth;
- **prime ideals, not integer primes**, on the algebraic side (`(p,r)` with
  `f(r)≡0`, dividing `a − bα` iff `a ≡ r·b (mod p)`) — a split prime to even
  order in the integer norm is still `𝔭¹𝔭̄¹ = (p)`, *not* a square, so ideal
  tracking is mandatory (the first wrong version factored nothing);
- **quadratic characters** `χ_q` (Adleman) to pin the unit/sign so the GF(2)
  dependency gives a true **element** square, not just a square norm;
- the ring map `φ: α ↦ m`, so `φ(β)² = ∏(a−bm) = v² (mod N)` → `gcd(φ(β)−v, N)`.

Verified (`python toy_snfs.py`): it factors `10^8+3`, `10^6+1`, `7^8+6`, `6^8+31`
end to end via a real algebraic square root in `ℤ[√c]`, and the degree-3 driver
collects hundreds of double-smooth relations in a genuine cubic field `ℚ(∛c)`
(`x³+5`, irreducible) with square-norm dependencies.

**Honest scope.** Degree 2 over an **imaginary** field (`c<0`, `N` just above
`b^k`) keeps the unit group finite, which is why the algebraic square root has the
exact closed form used here; a real field needs Schirokauer maps, and a cubic+
field needs Montgomery's square-root algorithm — the toy **stops** exactly there,
by design. And the special form is the whole point: GNFS on a *general* `N` must
first find a good polynomial with no `b^k` to exploit, then pay the §11 `L[1/3]`
cost. RSA moduli have no special form; nothing here touches them.

## 9. Factoring with a hint: the rounded-hint decoder and the lattice stage

A different kind of result lives in `../residue-lifts/`: **conditional** recovery
from partial information about the factors. The rounded-hint theorems show that
an exact reading of `floor(sqrt(p²−q²))` or `floor(sqrt(3p²+q²))` leaves **at
most one** larger-factor candidate, with certified error bounds for approximate
readings (`rounded_hints.py`). The paper notes that a *sufficiently accurate*
reading localizes `p` to a short interval from which **Coppersmith's method**
recovers it in polynomial time, but left that lattice stage unimplemented.

`residue-lifts/lattice_recovery.py` now implements it: an exact rational **LLL**
plus the **Howgrave-Graham** construction for the divisor `p ≥ N^{1/2}` recovers
`p` from a reading that pins it within `≈ N^{1/4}` — even when the interval holds
exponentially many integers (verified recovering `p` from the top ~60% of its
bits at 256-bit `N`).

**The honest boundary, which this does not cross.** The lattice *consumes* a
reading; it cannot *produce* one from `N`. A hint like `floor(sqrt(p²−q²))` is a
function of the secret factors — computing it from `N` is exactly factoring. The
required accuracy is `≈ N^{1/4}`, while for a balanced modulus the factor gap is
`≈ √N`, so the hint must be known to a vanishing fraction of its size; `N` alone
supplies it only in the Fermat regime (`p−q` already near `N^{1/4}`). The
repository's own harmonic-lattice experiment already measured this: with readings
computed from the known factors the lattice recovers them, but **from `N` alone it
recovered zero of 30 independent products**. So the achievement is real and
precisely bounded — we can name alternative targets and quantify the accuracy
they need — and closing the loop `N → hint` remains the factoring problem itself.

## 10. Weighted-sum candidate location (independent verification)

A parallel session published "Locating the Sawtooth" (a C/GMP `candidate_location`
tool and paper) with four exact results on the weighted factor sum
`F_{a,b}(x)=aN/x+bx`: (1) a partial-stationarity lift `F≡τ (mod D)` on a public
branch `x≡r (mod m)`, with the sharp image count `m/g`; (2) exact range of `F`
over the *eligible* source progression (tighter than the continuous interval);
(3) an inverse-budget window — pick a candidate budget `K`, derive the exact
region it certifies; (4) the width-minimizing weight `b_*=aN/(LU)`.
`sawtooth_locator.py` re-derives all four in pure Python and **self-verifies**
them against the paper's worked examples and brute force (`python
sawtooth_locator.py`: 5838 divisor-congruence checks, image size `=m/g`, 3000
range-vs-brute, 2000 budget-region, 3000 minimax-identity — all pass). The
results are correct.

Their honest scope (as the paper states): these are exact *local* planning tools
— they lift a branch, bound the sum, and say which region a budget covers, so
rows and weights can be compared by exact target count. They do **not** tell you
which branch holds the factor. Choosing a region that contains the productive
witness, at a cost below the saving, is the same wall as everywhere else in this
file: deriving it from `N` is factoring. The arithmetic was exercised on RSA-280
and RSA-2048 endpoints, but no challenge candidate was decoded and no region was
shown to contain a factor.

## 10b. The power-sum collapse theorem, as a sieve (verified)

The strongest sieve-specific result in the sawtooth line, independently
reproduced in `powersum_collapse.py`. For an odd prime `ℓ∤N` and a proposed
factor sum `s=p+q`: the power sums `T_k=p^k+q^k` obey `T_0=2, T_1=s,
T_k=s·T_{k-1}−N·T_{k-2}`, so **passing the entire infinite family of degree
filters ⟺ `s²−4N` is a square mod `ℓ²`** (⟺ `z²−sz+N` splits mod `ℓ²` ⟺ a real
pair `(p,q)` exists mod `ℓ²`, which realizes every `T_k` at once). So the family
collapses to one QR-mod-`ℓ²` test — more degrees buy nothing. A direct `ℓ³` test
is **strictly stronger**, rejecting some family-passers, exactly in the ramified
case `ℓ | s²−4N`. Brute-force verification: family == disc-square set mod `ℓ²`
(50/50), degrees 1–6 already collapse to it (50/50), and `ℓ³` strictly stronger
in 21/50 trials — every such `s` ramified, as predicted. `allowed_sums(N, ℓ, e)`
/ `passes(...)` expose the collapsed filter (`e=2` family, `e=3` the stronger
ramified test). This says *exactly* when another million degrees are redundant
and where new information (the `ℓ³` level) can enter — but it is still a
constant-factor residue filter, subject to §11's wall.

## 10c. Sawtooth-A: the certified-exclusion frontier comparator (verified)

`sawtooth_frontier.py` turns the locator (§10) into a planning primitive. Work on
the **factor-sum axis**: for `N=pq` the only productive sum is `S*=p+q`, and one
test settles any candidate `S` — `disc=S²−4N` a perfect square ⇒ **FIND** (recover
`p,q`), else `S` is a **certified exclusion**. A public *row* `(a,b,m,r,K)` is a
budget window: its `K` targets are the sums `S≡τ (mod D)` it tests, each a find or
a certified exclusion. The comparator ranks rows by **exclusion-per-cost**
`|new sums|/K`, greedily lays the most efficient, and advances the cut (smallest
uncovered `S`), stopping the instant a laid row hits `S*`.

Self-verified (`python sawtooth_frontier.py`): **soundness** — the true sum is
never certified-excluded (250/250; it always classifies FIND, and no `S≠p+q` ever
yields a false witness); **completeness** — the frontier recovers the factor
(150/150); the greedy order is **efficiency-monotone** (150/150); and **no free
lunch** — every exclusion costs one test, so cover cost ≥ sums covered (150/150).

The honest wall is explicit and measured here. Branch rows only *partition* the
axis by residue class, so settling it costs exactly the axis width. For a balanced
semiprime (`|p−q|~√N`, the RSA regime) that width is `Θ(√N)`: the verified curve
has `log₂(width)` slope **0.500** in the bit length (40-bit → 2¹⁷·⁴, 200-bit →
2⁹⁷·⁴). So even this best-case local frontier costs `~2^(bits/2)=√N` — *worse* than
the `N^{1/4}` Pollard–Strassen MITM bound of §11. The comparator chooses which
published rows to buy first and finds a factor the moment a row covers `S*`; it
does **not** shrink the exponential total. Nothing here factors a balanced RSA
modulus.

## 10d. Sawtooth factor-band geometry — sources A/B/C, verified (`factor_band_geometry.py`)

The factor-bands study learns a product's ratio `R=q/p` from its size across
anonymous sources (A narrow+overlap, B unrestricted, C wider band, …). Its
reductions rest on three exact facts about the continuous size model (factors
scaled into `[½,1]`, designated factor density `h`, cofactor uniform,
`z=N/2²⁰⁴⁸`), independently reproduced and **Monte-Carlo-verified** here:

- **Conditional ratio law** `P(R≤r|z) = [g(√(z/r))−g(√(zr))]/g(z)` with
  `g(z)∝∫_z¹ h(x)/x dx`. MC on a band matches the closed form to ≤0.0024.
- **One-guess ceiling (source B).** For two independent uniform factors, `log R`
  at fixed `z` is uniform on `[0,−log z]`; the best single estimate (harmonic mean
  of the support) succeeds with `[1−e^{−w}−w/2]/D`, `w=log((1+e)/(1−e))`,
  `D=(1−log2)/2` — **6.38850043 %** for the ratio at `e=1 %`, **12.52142659 %** for
  the larger factor (`2w`), both reproduced exactly and matched by MC (6.36 %).
  Unrestricted factors carry no band, so size buys **0 %** reduction — exactly the
  B row.
- **Side-selection / isolation.** On the induced `1/v` density a parent `[l,l+2h]`
  splits at its midpoint with `P(left)=ln((l+h)/l)/ln((l+2h)/l)` (MC 0.54198 vs
  0.54186) — the exact per-turn bias of the bisection.

The band-knowledge reduction is reproduced directionally and in magnitude: a
narrow band (`[0.70,0.76]`) cuts mean-absolute ratio error **76.7 %** vs the
`z^{-1/2}` midpoint — matching Source A — a wider band less, and unrestricted
**0.0 %** (Source B). Honest scope, as the study states: these sharpen a ratio
*forecast* from size; they establish **no** speedup for exact factorization.

## 11. The wall, measured (candidate-location cost curves)

`candidate_extraction_demo.py` runs the three candidate-extraction strategies on
balanced / close / unbalanced semiprimes (20–40 bit) and logs full cost, to show
the exponential wall as data rather than argument. Balanced-input log-log slopes
(`cost ~ N^slope`), 6-sample means:

| strategy | metric | measured slope | meaning |
| --- | --- | ---: | --- |
| sieve the sum interval | positions scanned | **0.46** | `~N^{1/2}` |
| streaming CRT | positions scanned | **0.46** | identical scan |
| streaming CRT | disc-tests | — | scan `/ ~2^k` (constant-factor filter) |
| MITM (Pollard–Strassen) | giant steps | **0.26** | **`~N^{1/4}`, the √-of-search** |
| MITM (Pollard–Strassen) | multiplications | **0.50** | `~N^{1/2}` naive (FFT → `Õ(N^{1/4})`) |

So the residue filter is a constant-factor win (same `N^{1/2}` scan, ~`2^k`×
fewer exact tests), and meet-in-the-middle buys exactly the square root —
`N^{1/4}` giant steps, the 1976 Pollard–Strassen / BSGS bound, beaten by Harvey's
`N^{1/5}`. **Close factors are trivial** (the sieve finds them at candidate ~1 at
every size); **unbalanced** sums overshoot the interval so the sum-sieve caps out,
while MITM finds the small factor in ~1 block. Every path is exponential in the
bit length. This is the empirical form of the boxed central question — producing
`≤ b^c` candidate sums from `N` in `≤ b^d` work would be factoring in P — which
nothing in the framework moves. Run: `python candidate_extraction_demo.py`
(record in `challenges-extraction-demo.json`).

## References

- R. S. Lehman, *Factoring large integers*, Math. Comp. 28 (1974).
- D. Coppersmith, *Small solutions to polynomial equations, and low exponent RSA
  vulnerabilities*, J. Cryptology 10 (1997); N. Howgrave-Graham, *Finding small
  roots of univariate modular equations revisited* (1997).
- A. K. Lenstra, H. W. Lenstra, L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982) — LLL.
- H. W. Lenstra Jr., *Factoring integers with elliptic curves*, Ann. of Math.
  126 (1987); P. L. Montgomery, *Speeding the Pollard and elliptic curve methods
  of factorization*, Math. Comp. 48 (1987) — the Montgomery-curve form.
- C. Pomerance, *The quadratic sieve factoring algorithm* (1985); R. D.
  Silverman, *The multiple polynomial quadratic sieve*, Math. Comp. 48 (1987) —
  the Knuth–Schroeppel multiplier scoring; FLINT `qsieve` docs; Wikipedia,
  *Quadratic sieve*. Recent: *Smooth Subsum Search*, arXiv:2301.10529.
- D. Shanks, *SQUFOF* (Square Forms Factorization); J. Gower & S. Wagstaff,
  *Square form factorization*, Math. Comp. 77 (2008) — the multiplier race.
- W. Hart, *A one line factoring algorithm*, J. Aust. Math. Soc. 92 (2012).
- P. L. Montgomery, *Modular multiplication without trial division*,
  Math. Comp. 44 (1985).
- J. M. Pollard, *A Monte Carlo method for factorization*, BIT 15 (1975);
  *Theorems on factorization and primality testing*, Proc. Camb. Phil. Soc. 76 (1974).
- R. P. Brent, *An improved Monte Carlo factorization algorithm*, BIT 20 (1980).
- P. L. Montgomery & A. Kruppa, *Improved stage 2 to P±1 factoring algorithms* (2008).
- D. Harvey & M. Hittmeir, *A time-space tradeoff for Lehman's method*,
  arXiv:2006.16729 — the `N^{1/6}/(4√k)` window.
- J. Sorenson & J. Webster, *Strong pseudoprimes to twelve prime bases* (2015) —
  the deterministic Miller–Rabin bound.
