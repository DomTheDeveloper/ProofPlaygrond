# Features from existing factoring solvers

A survey of the leading open factoring tools and what, of their feature sets, this
solver has and still lacks. The point is to borrow proven techniques, not to claim
new ones; a balanced RSA modulus remains out of reach of everything here short of a
full number field sieve.

## Solvers surveyed

- **GMP-ECM** (Zimmermann et al.) — the reference ECM, with an optimal
  (B1, expected-curves) schedule per target factor size and a Brent–Suyama stage 2.
- **YAFU** (Buhrow) — an orchestrator: trial division + Pollard rho, P−1, P+1,
  SQUFOF, Fermat, Lehman, then an **escalating ECM pretest**, then SIQS/MPQS, then
  NFS, selected automatically by input size.
- **msieve** — SIQS and the NFS postprocessing (linear algebra, square root).
- **Pari/GP, SymPy, FLINT** — `factorint`-style combinations of trial/rho/P−1/ECM/MPQS.
- **CADO-NFS** — the complete number field sieve pipeline.

Sources: Zimmermann, [Optimal parameters for ECM](https://members.loria.fr/pzimmermann/records/ecm/params.html)
and [20 years of ECM / Math. Comp. 79 (2010) 1191–1208](https://members.loria.fr/PZimmermann/papers/ecm-submitted.pdf);
[YAFU](https://github.com/bbuhrow/yafu).

## What we already have (after merging both sessions' work)

Trial division, Fermat, **Lehman**, **Hart's one-line (OLF)**, Pollard rho (Brent),
Pollard P−1 (+ a stage two), Williams P+1, **SQUFOF**, Lenstra ECM (two independent
implementations), a classroom quadratic sieve, the atlas progression/missing-sum
sieves, and a size-aware splitting ladder (`strategies._ladder`) that runs cheap
probes first and escalates. That already covers most of YAFU's method list except
SIQS/NFS and the *optimal* ECM escalation.

## What we added: the GMP-ECM optimal B1 escalation ladder

Our ladders ran ECM at a fixed, small B1 (≤ 11,000), which only reaches ~20-digit
factors. GMP-ECM and YAFU instead **escalate B1** with the number of curves that is
optimal for each factor size, pretesting cheaply before paying for a sieve.
`ecm_schedule.py` encodes the published schedule and runs it:

| factor digits | B1 | ~curves |
| ---: | ---: | ---: |
| 20 | 11,000 | 86 |
| 25 | 50,000 | 214 |
| 30 | 250,000 | 430 |
| 35 | 1,000,000 | 904 |
| 40 | 3,000,000 | 2,350 |
| 45 | 11,000,000 | 4,480 |
| 50 | 43,000,000 | 7,553 |

`ecm_escalate(n, max_digits=…, time_budget=…)` runs the levels cheapest-first with a
chosen backend (default: `factor_portfolio.lenstra_ecm`, whose nearest-giant
baby-step/giant-step stage two measured ~25× faster than the naive stage two in
`ecm.ecm`), returning a verified divisor or an honest stop reason. It is wired into `factor_portfolio` as an optional
stage (`ecm_ladder_digits`, off by default) and is **on in strong mode**
(`STRONG_OPTIONS["ecm_ladder_digits"] = 25`, and `solve(..., factor_strength="strong")`).
Verified by `check_ecm_schedule.py` (table sanity + a recovered, product-checked
~20-digit factor at level one in ~2 s). Reaching the 40–50 digit levels is available
by raising `max_digits`/budget; in pure Python those levels cost minutes to hours, as
the curve counts show — the C engine in `c/` runs the same curves ~4× faster.

## What we added: an N-only geometry router over the schedule

YAFU and `factorint` choose the method order by input size; our `factor_integer` ran a
fixed order, paying the balanced half-sum sieve (progression + missing-sum) before ECM
at every size. The locator leaderboard (`locator_benchmark.py`) and a fresh ablation
show that sieve is the cheap winner only up to ~64 bit and dead weight past ~72, where
ECM does all the work. `geometry_router.py` routes the stage budgets by
`bit_length(N)` at that measured crossover — full sieve ≤64 bit, a quartered probe
65–71, skip ≥72 with the budget moved to more ECM curves and a longer rho; every
threshold and boost factor lives in `geometry-router.config.json` (a `--config` flag),
so the move is tunable, not hardcoded. Same math and backends; only the schedule moves.
Measured (fresh, 16/size/geometry): a 1.2–1.8× median-latency cut above the crossover
and *more* solves at the top (balanced 80/88/96 bit, e.g. 11→16 of 16 at 96 bit), with
a passing solve-rate guardrail (never fewer than the fixed order) on every geometry.
Against `sympy.factorint` on the fixed `codes/` bank (`codes_baseline.py`, sympy 1.14):
default 28/31, routed 29/31, sympy 30/31; on the 28 all three solve, routed 3510 ms vs
sympy 4081 ms (1.16×) and faster than the default order. It is a constant-factor
scheduling win, not a new exponent; it still abstains on a balanced RSA-scale modulus.
`factor_routed(N)` / `route_options(N)` / `load_config()`; artifacts
`artifacts/solver-strength/portfolio-ext/{geometry-router,codes-baseline}.json`.

## Surveyed but deferred (with reason)

- **SIQS / MPQS (self-initializing / multiple-polynomial QS).** The real workhorse
  for balanced 60–100-digit inputs (msieve, YAFU). We have only a single-polynomial
  classroom QS. SIQS is a large implementation (polynomial switching, large-prime
  double-partials, block-Lanczos linear algebra) and is the highest-value next build.
- **Number field sieve (CADO-NFS).** The only route to the smaller RSA challenges on
  real hardware; an external-binary integration, not a pure-Python addition.
- **Multi-threaded ECM.** YAFU/GMP-ECM run curves in parallel; our C engine is
  single-threaded. OpenMP over curves would give a ~4× wall-clock gain on this host.
