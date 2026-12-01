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

1. **SIQS (self-initializing QS).** The #1 step. Share one expensive leading
   coefficient `A` across `2^{k-1}` polynomials, generating each `B` and updating
   all factor-base roots in `O(1)` by a Gray-code walk, so polynomial switching
   stops dominating. ~5–20× over MPQS. Ceiling: a good SIQS reaches **~100
   digits (~330 bit)**; even in pure Python it should clear ~180–230 bit.
2. **Sparse linear algebra: block Lanczos / block Wiedemann.** Gaussian
   elimination is `O(n³)` and dense; past ~60 digits the matrix step dominates
   and must become `O(n²·density)` over GF(2). Required to use a large factor
   base at all. This is the gate to everything past ~200 bit.
3. **Large-prime variation (1LP/2LP/3LP).** Keep "almost-smooth" relations with
   one or two large primes and recombine them into full relations via
   cycle-finding (union-find on the large-prime graph). A 2–10× relation-yield
   multiplier in practice — cheap to bolt onto SIQS.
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

## 12. The locator leaderboard: scan vs tests, measured per predictor

Sections 9–11 score N-only locators by *bits removed* (`sum_locator.py`) and by
*extraction slope* (`candidate_extraction_demo.py`). Both conflate two costs that a
reviewer of "candidate location" needs kept apart. `locator_benchmark.py` is the
missing head-to-head board. For `N = p·q` it measures, for each N-only predictor, the
work to *reach* the true half-sum `a* = (p+q)/2` from the anchor `a0 = ⌈√N⌉` (Fermat:
`a*² − N = ((p−q)/2)²` is a square), split into:

- **scan** — candidate positions the predictor must **visit**;
- **tests** — positions that reach the expensive square-test on `a² − N`.

Every predictor keeps `a*` (the forced class is a necessary congruence on the true
`S`; `a*² − N` is an integer square, so it passes the square screen at every prime),
so the board compares *work to the same answer*, never a lost answer.

**Computed exactly, in time independent of `bits(N)`.** Each cost is the number of
integers in `[a0, a*]` lying in a residue set modulo a fixed modulus (the forced
class mod `M`, the sieve-survivor set mod `∏ℓ`, built once per `N` by CRT). The board
counts them in closed form — one big-integer `divmod` plus a binary search over the
fixed allowed-set — instead of walking the `~N^{1/2}` interval. So it runs at
**cryptographic sizes**, 64→512 bit, not just the walkable small cases. A self-test
checks the exact counts against a reference walk and the scan/test identities.

Measured on fresh random balanced semiprimes (seed 20261201, 60 samples/size, ten
sizes 64→512 bit), sieve primes `{3,…,19}`:

| predictor | scan slope | tests slope | what it cuts | 512-bit median |
| --- | ---: | ---: | --- | --- |
| `fermat` (bare interval) | **0.500** | 0.500 | nothing — baseline `~N^{1/2}` | scan `2^247` |
| `forced` (step `S≡s0 mod M`) | **0.499** | 0.499 | **scan ×3.8** (steppable congruence) | scan `2^245` |
| `sieve` (square-screen each visit) | **0.500** | 0.499 | **tests ×137**, scan unchanged | tests `2^240` |
| `forced+sieve` | 0.499 | 0.499 | both constant factors | tests `2^239` |

The slopes are now dead-on `1/2` across the whole 64→512-bit range, and the predictors
sit at **fixed vertical offsets** below `fermat` — the constant factors, which do not
grow with `N`. The one conceptual point the scan/test split makes precise: **only a
steppable constraint lowers the scan.** A congruence `S ≡ s0 (mod M)` lets you jump
between class members, so `forced` cuts the scan by its class spacing — a constant
factor (≈4×), never the exponent. The square screen is *necessary* but **not steppable
from `N`**: you cannot know whether `a` survives without visiting it, so it leaves the
scan at `N^{1/2}` and only thins the tests (≈137×). At crypto sizes the tests slope is
`1/2` too; the old 24–48-bit run saw a dip only because the interval was shorter than
the sieve period `∏ℓ ≈ 2²²` (a finite-size plateau, not a slope). You *can* make the
screen steppable by precomputing the allowed residues mod `∏ℓ` and stepping them — the
streaming-CRT trade of §11 — but that pays `O(∏ℓ)` to buy the same constant factor.

A fixed **scan budget** `K = 2²⁰` shows the wall as reachability, and the constant
factor as its only lever: balanced `fermat` hit-rate falls `1.0` (≤48 bit) → `0.55`
(56) → `0.08` (64) → `0` (80), while the ×3.8 scan cut of `forced` lifts those same
rows to `0.82` and `0.23` — real, useful, and still powerless against the slope.
**Close** factors recover at scan ≈ 1 at every size; **unbalanced** `a* ≈ p/2` sits far
above `a0`, so the √N-anchored locator hits `0` beyond ~32 bit — the data-driven rule
to route unbalanced `N` to small-factor search (trial/ECM), not the sum interval.

Part B measures *why* the scan slope cannot drop: the forced `S`-modulus `M` stays flat
at **≈3.1–3.3 bits mean (≤4.6 max)** across 32→512 bit `N` — the free N-only narrowing
of `S` beyond the interval is `O(1)` bits, confirming §9/`sum_locator` on fresh data out
to key sizes. Only `ℓ = 3` ever forces a unique sum-class (~55% of `N`); no larger prime
does.

Run `python locator_benchmark.py` (artifact:
`../../artifacts/candidate-location/locator-leaderboard.json`). The board gives a new
proposal a scored ladder: to matter for balanced keys it must bend a *scan* slope below
`1/2`, which nothing N-only here does.

## 13. From the leaderboard to the solver: an N-only geometry router

§12 explains *why* the balanced half-sum sieve must fail past a point (its candidate
budget covers a vanishing fraction of a scan that grows like `N^{1/2}`); a fresh
`bench_portfolio_ext ablation` pins *where*: on default budgets the progression sieve
solves fresh balanced semiprimes entirely at 48–56 bit, splits with ECM at 64 bit,
and is dead weight by 72 bit, where ECM does all the work. But `factor_integer` runs
its stages in a fixed order, so above the crossover it still pays the full progression
and missing-sum budgets — reaching the answer essentially never — *before* starting
the ECM run that solves the input.

`geometry_router.py` wires the measured crossover into the schedule. Using only
`bit_length(N)` it keeps the cheap universal stages that pay at every size (small
trial, the close-factor Fermat prefix, the 2-adic midpoint), and then: **full** sieve
at `≤64` bit, a quartered **probe** at `65–71` (a guard), and **skip** the balanced
sieve at `≥72`, moving that budget into more ECM curves and a longer rho. All of those
thresholds and boost factors live in `geometry-router.config.json` (and a `--config`
flag), so the budget move is a tunable knob, not a hardcode. Same math, same backends,
same verified-pair contract; only the stage budgets move.

Router vs the fixed order, fresh inputs, 16/size/geometry, seed 20261201:

| bits | balanced solved (fixed → routed) | balanced median ms (fixed → routed) | speedup |
| ---: | --- | --- | ---: |
| 48 | 16 → 16 | 0.41 → 0.46 | 0.90× |
| 64 | 16 → 16 | 3.7 → 3.6 | 1.03× |
| 68 | 16 → 16 | 106.5 → 105.9 | 1.01× (probe) |
| 72 | 16 → 16 | 161.2 → 149.1 | 1.08× |
| 80 | **15 → 16** | 243.7 → **146.1** | **1.67×** |
| 88 | **15 → 16** | 454.8 → **248.8** | **1.83×** |
| 96 | **11 → 16** | 448.6 → 393.0 | 1.14× |

Honest reading. Below the crossover the router is a no-op (≈1.0×, full sieve kept; the
sub-millisecond 48-bit wobble is measurement noise). The 65–71 probe band is roughly
neutral (≈1.0×) — a conservative solve-rate guard that neither helps nor hurts much.
Above 72 bit it drops the dead sieve and reaches ECM sooner, cutting median latency
1.2–1.8×, and because the skipped budget becomes more ECM curves it *also solves more*
at the top (balanced 80/88 bit **15 → 16**, 96 bit **11 → 16** of 16). The **solve-rate
guardrail passes on every geometry and size** — the router never solves fewer than the
fixed order. Unbalanced inputs see the same latency win; close factors are
sub-millisecond either way (noise at the 0.01 ms floor, not a real cost).

Against **sympy.factorint** on the fixed `codes/` bank (`codes_baseline.py`, sympy
1.14.0, 5 s cap): default solved 28/31, routed 29/31, sympy 30/31; on the 28 codes all
three solve, default took 4520 ms, routed **3510 ms**, sympy 4081 ms — routed is
**1.16×** sympy and faster than the default order, the same scheduling win end-to-end.
The honest exception the bank exposes: the smooth-`p±1` codes defeat both bounded
portfolios at default budgets (sympy gets them), and there the router is *slower to
abstain* because it spent the reallocated ECM budget — moving budget to ECM helps only
when ECM can pay.

This is exactly the win §12 said was on the table and no more: a **constant-factor
scheduling improvement and a cleaner budget allocation**, not a new exponent. Both the
router and the fixed order still abstain on a balanced RSA-scale modulus. Run `python
geometry_router.py` (artifact
`../../artifacts/solver-strength/portfolio-ext/geometry-router.json`) and `python
codes_baseline.py` (artifact `.../codes-baseline.json`); the module also exposes
`factor_routed(N)`, `route_options(N)`, and `load_config()` for callers.

## 14. Milestone: the rank of the first productive window (scored blind)

The leaderboard (§12) scored single candidates; a solver works in *windows*, and the
review's open question is sharper: does any cheap N-only *ordering of windows* put the
productive one — the window holding the true half-sum `a*` — near the front?
`window_rank_benchmark.py` answers it as the review specifies. On fresh balanced
semiprimes it cuts `[⌈√N⌉, isqrt(2N))` into ~4096 equal windows, orders them three ways
from `N` alone, and reveals the productive index `j*` only at scoring:

- **geometric** — increasing `a` (the Fermat scan);
- **random** — a per-`N` permutation;
- **proposed** — descending square-sieve survivor count per window (the exact CRT count
  from §12), the repo's "richer in admissible sums" heuristic.

Blind result (200 samples/size, 40–72 bit), median relative rank (rank / #windows) and
the fraction landing in the first 10%:

| ordering | median rel. rank | in first 10% |
| --- | ---: | ---: |
| geometric | **≈0.01** | **≈0.97** |
| random | ≈0.48 | ≈0.11 |
| proposed | ≈0.30–0.47 | ≈0.12–0.20 |

The reading is clean and negative in the useful way. The geometric scan already puts
the productive window in the first ~1% of the interval — the small-half-gap bias
(`a*−⌈√N⌉ ≈ (p−q)²/8√N`, concentrated near 0) front-loads it, and that is the one real
N-only signal. The **proposed density ordering ties the random one, not the geometric
one**: window survivor density carries *no* localization beyond "start at √N", and at
no tested size does it beat geometric (the benchmark records this in
`proposed_beats_geometric_bits`, empty). This is the window-level form of §12's
no-free-lunch result, and it sharpens where the real cost is: locating the front window
is free (scan from √N); the wall is that even the front ~1% is `Θ(√N/width)` windows at
crypto scale. Run `python window_rank_benchmark.py` (artifact
`../../artifacts/candidate-location/window-rank.json`).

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
