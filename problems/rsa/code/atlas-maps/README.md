# The semiprime atlas solver

## Verified factoring and the missing-sum integration

`solve(N)` now returns `status`, `factors`, and a detailed `factorization` result
in addition to its existing observations. A `factored` result is a proper
integer split verified by exact division and multiplication. It does not assert
that either factor is prime. Under the semiprime promise, it is the desired
prime pair. An inconclusive bounded search returns `unknown`; a decided residue
class is never counted as a factorization.

```python
from geniustree import solve

answer = solve(47897, include_catalog=False)
assert answer["status"] == "factored"
assert answer["factors"] == (211, 227)
assert answer["factorization"]["verified"]
```

The default schedule reuses existing small divisors and norm/progression
witnesses, handles even inputs and exact squares, tries a short Fermat prefix,
activates the existing progression sieve automatically, then tries the bounded
missing-sum sieve, Pollard p-1 stage one, and Brent's Pollard-rho variant. It
then runs the complementary stages added later: a bounded Lenstra ECM round in
the default, with Williams p+1, a p-1 stage two, and a quadratic-sieve backend
available on request (see *Complementary stages* below).
Progression search tries equal factor bit lengths and then a factor ratio at
most two, using endpoints calculated from N. These are search choices, not
certified information about the hidden factors. Their block and square-test
budgets are shared across both domains. Any returned pair is independently
verified, and failure never excludes factors outside the searched domains.

Two further classical sieves — [Lehman's multiplier search](#optional-lehman-and-p1-sieves)
and [Williams' p+1](#optional-lehman-and-p1-sieves) — are wired into the same
schedule between the sum stage and p-1, and between p-1 and rho, respectively.
Both are **disabled by default** (budget `0`), so every measured default result
on this page is unchanged by their addition; set their budgets to enable them.

The [completed capability audit](../../artifacts/solver-strength/) records the
paired results, exact inputs, hardware, timings, source hashes, and limitations.
On 224 fixed equal-width prime-pair inputs, the old default found 6 splits and
the updated default found 154. All 32 examples in each of the 23–24, 31–32,
39–40 and 47–48-bit groups split; 26/32 in the 63–64-bit group split; none of
the 95–96 or 127–128-bit groups split under the default budgets. These are
finite distribution-specific observations, not a promise to factor every
64-bit integer. None of the tested RSA-100, RSA-280 or RSA-2048 inputs split.

### What was taken from the uploaded experiments

The attached extraction experiments use a candidate sum S and the identity
`D = S*S - 4*N`. When D is a nonnegative square and parity matches, the factors
are `(S-sqrt(D))/2` and `(S+sqrt(D))/2`; their product is checked exactly.
The new `missing_sum.py` applies this decoder to the repository's stronger
prime-square and dyadic screens. It handles arbitrary Python integers and
keeps one 4096-position half-sum mask live at a time. Both empty-block traversal
and emitted candidate work are capped. It shares the progression index instead
of building a second copy of the same prime-square tables.

The optional SplitCRT path connects the already-published
[`residue-lifts/engine.py`](../residue-lifts/engine.py) to `solve`:

```python
answer = solve(47897, sum_window=(430, 446), sum_strategy="split_crt",
               include_catalog=False)
assert answer["sum_search"]["factors"] == [211, 227]
assert answer["sum_search"]["candidates_tested"] == 1
```

This example receives a supplied window; it is a decoder demonstration, not
evidence that such a narrow interval is generally available from N. SplitCRT
guards the sum of component moduli before index construction and predicts both
half-table sizes before materializing them. Default limits are 10,000 total
component-modulus units, 100,000 entries per half, two period pieces and 256
tested survivors. `split_sum_options` can explicitly change those limits.
Period limits charge empty traversal too. The code reports setup, query,
verification, index storage and workspace costs separately.

The [attachment audit](../../artifacts/solver-strength/attachment-audit.md)
records which original identities and experiments reproduced. The original
NumPy sieve allocated its full interval, and its claimed fixed CRT/MITM
exponents were extrapolations that omitted important work. Those claims are
not carried into this implementation. Counts of square tests alone do not
measure total time.

### Budgets, diagnostic mode and compact output

| `factor_options` key | Default | Scope |
| --- | ---: | --- |
| `fermat_steps` | 16 | Initial exact half-sum positions |
| `progression_blocks` | 256 | Global blocks across automatic progression domains |
| `progression_squares` | 16 | Global candidate square tests across those domains |
| `sum_blocks` | 64 | Segmented half-sum blocks, including empty blocks |
| `sum_candidates` | 256 | Tested modular survivors |
| `lehman_multipliers` | 0 | Lehman multipliers `k` to screen (off by default) |
| `lehman_squares` | 0 | Global square tests across all Lehman windows (off by default) |
| `pminus1_bound` | 1000 | Stage-one prime-power plan, using bases 2 and 3 |
| `pplus1_bound` | 0 | Williams p+1 stage-one plan, sharing the p-1 plan (off by default) |
| `rho_steps` | 50,000 | All rho polynomial evaluations, including replay |
| `rho_restarts` | 4 | Reproducible walks sharing the evaluation budget |
| `pminus1_b2` | 0 | p-1 stage-two prime bound; stage one only when ≤ `pminus1_bound` |
| `pplus1_bound` | 0 | Williams p+1 stage-one bound; 0 disables p+1 |
| `pplus1_b2` | 0 | Williams p+1 stage-two bound |
| `ecm_curves` | 30 | Lenstra ECM curves; the main medium-factor addition |
| `ecm_b1` | 11,000 | ECM stage-one smoothness bound |
| `ecm_b2` | 0 | ECM stage-two bound; stage one only when 0 |
| `qs_max_bits` | 0 | Quadratic-sieve backend when `2 < bit_length(N) ≤` this |

Each option accepts a nonnegative integer; zero disables that budgeted stage.
Even/square and already available factor witnesses remain usable with zero
search budgets. These are operation caps, not wall-clock deadlines. The
six-part cost records use explicit bit-arithmetic models and do not claim
polynomial-time recovery from N.

```python
answer = solve(N, include_catalog=False,
               factor_options={"rho_steps": 200000, "pminus1_bound": 10000})
```

`include_catalog=False` omits the large expression catalogue while keeping the
observations and factor search. `factor_search=False` disables the new portfolio
and returns the previous diagnostic observations; top-level status is `not_run`.
The directly callable `factor_portfolio.factor_integer(N)` runs the portfolio
without generating the atlas profile. Explicit `tooth_bounds`, `minus3_blocks`
and other original diagnostic options retain their existing meanings.

`sum_window["compatible_sums"]` keeps the original seven-prime local predicate,
but its list and traversal are now bounded by the sum options. **Check
`sum_window["complete"]` before treating that list as complete.** The separate
`sum_search` uses stronger filters and actual discriminant recovery. A factor
witness, a complete supplied interval, and a budget stop are distinct outcomes.
Independent even/square/GCD shortcuts can find factors outside a supplied
interval; the interval scopes the sum search only. The standalone
`residues.candidate_sums` remains an explicitly unbounded streaming interface.

Equivalent CLI commands:

```sh
python geniustree.py 47897 --no-catalog
python geniustree.py 47897 --no-catalog --sum-window 430 446 --sum-strategy split_crt
python geniustree.py 47897 --no-factor-search
python geniustree.py 47897 --factor-rho-steps 200000 --factor-pminus1-bound 10000
```

### Complementary stages, weak/strong, and the code bank

Four classical stages extend the portfolio beyond the original small/close/smooth
coverage, each returning a split verified by exact division or abstaining:

- **Lenstra ECM** (`lenstra_ecm`, Montgomery curves, Suyama parametrization, two
  stages) — the main addition. It finds a *medium* prime factor that trial
  division, Fermat and rho all miss, in time governed by the smaller factor rather
  than by `log N`, so a balanced RSA modulus stays out of reach. On the default
  (`ecm_curves=30, ecm_b1=11000`) it is what lets `solve` split balanced 80–96-bit
  products that the pre-ECM default could not.
- **Williams p+1** (`williams_pplus1`, Lucas chains, two stages) — complements
  p-1 by succeeding when `p+1` is smooth for a seed with `(seed²-4 | p) = -1`.
- **Pollard p-1 stage two** (`pollard_pminus1_stage_two`) — extends stage one to
  one extra prime in `(B1, B2]`.
- **Quadratic-sieve backend** (`quadratic_sieve_stage`) — calls the classroom
  sieve in [`../tooth-midpoint/quadratic_sieve.py`](../tooth-midpoint/quadratic_sieve.py)
  for a balanced product when `qs_max_bits` is set and NumPy is present.

The measured marginal gain of these stages, a schedule study, a QS demonstration
and a `sympy.factorint` baseline are in
[`../../artifacts/solver-strength/portfolio-ext/`](../../artifacts/solver-strength/portfolio-ext/).
Headline: on fixed balanced cohorts the pre-extension default split 0/16 at both
80 and 96 bits, while the new default splits 16/16 at 80 bits and 10/16 at 96 bits,
every one via ECM. None of this factors an ordinary RSA challenge number.

**Weak and strong indicators.** `solve(N, factor_strength=...)` (CLI `--weak` /
`--strong`) selects effort. `"weak"` runs `factor_portfolio.weakness_scan`, a fast
screen for red flags a securely generated RSA modulus does not have — a small,
close, smooth-`p±1`, or medium factor, or a perfect power — and reports any factor
it recovers; a clean scan is evidence of absence of *those* weaknesses only.
`"strong"` runs the maximum-effort bounded preset (`STRONG_OPTIONS`: large ECM,
p+1, p-1 stage two and the QS backend) and still abstains on a balanced modulus
rather than guessing. The default (`None`) is unchanged.

```python
solve(N, factor_strength="weak")    # ans["weakness_scan"], ans["status"]
solve(N, factor_strength="strong")  # maximum-effort bounded portfolio
```

**The code bank.** [`codes/`](codes/) holds the data: `challenge_codes.json` (the
unmodified RSA numbers, verified), matched known-factor `mirror_codes.json`, a large
`test_codes.json`, and a `*_notes.json` beside each. `codes/README.md` states the
rules; `codes/build_codes.py` regenerates the derived files. `challenges.txt` is a
human-readable export of the challenge codes, and `techniques.txt` lists one RSA
per technique (regenerate with `check_factor_techniques.py --emit`).
### Optional Lehman and p+1 sieves

Two additional classical sieves extend the portfolio's reach without changing
any default behaviour. Both are bounded, return `unknown` on an exhausted
budget, and have every returned split checked by exact multiplication.

**Lehman's multiplier search** screens `b*b = a*a - 4*k*N` over multipliers
`k = 1..lehman_multipliers`, each across a near-root window sized from the
integer sixth root of N. It reaches factors in roughly the middle range
`N**(1/3)..N**(2/3)` — including the *unbalanced* pairs that the Fermat prefix
(too far from `sqrt(N)`) and the ratio-at-most-two progression sieve both miss.
A perfect square yields a factor through `gcd(a ± b, N)`.

```python
from factor_portfolio import lehman

out = lehman(211 * 10007, max_multipliers=64, max_squares=20000)
assert out["factors"] == (211, 10007)          # ratio ~47, below the Fermat/progression reach
assert out["reason"] == "found" and out["multipliers_tried"] == 47

# A factor below N**(1/3) is outside Lehman's range; the budget stop is honest.
miss = lehman(223 * 1000003, max_multipliers=400, max_squares=200000)
assert miss["factors"] is None and miss["reason"] == "multiplier_budget"
```

**Williams' p+1** runs stage one over Lucas `V`-sequences with `Q = 1`, reusing
the same cached prime-power plan as Pollard p-1. For a seed `P` whose
discriminant `P*P - 4` is a quadratic non-residue modulo a prime factor `p`, the
relevant order divides `p + 1`. When that order divides the stage-one exponent
`M = lcm(1, ..., pplus1_bound)`, the iterate satisfies `V_M ≡ 2 (mod p)`.
This can produce a proper factor through `gcd(V_M - 2, N)` if the other factor
has not also collapsed. Having only small prime divisors is insufficient when
a required prime power exceeds the bound. The p+1 and p−1 smoothness classes
can overlap; p+1 adds a different order condition. Several fixed seeds are tried
without guaranteeing a useful discriminant or a proper split.

```python
from factor_portfolio import williams_pplus1

# 839 + 1 = 2**3 * 3 * 5 * 7, smooth, so a bound >= 8 recovers the factor.
out = williams_pplus1(839 * 1000003, bound=64)
assert out["factors"] == (839, 1000003)
```

Both run inside `solve`/`factor_integer` only when their budgets are set. Enable
them through `factor_options` or the auto-generated CLI flags; set the earlier
budgets to `0` to isolate a stage for study:

```sh
python geniustree.py 2111477 --no-catalog --sieve-index-limit 0 \
  --factor-fermat-steps 0 --factor-progression-blocks 0 --factor-sum-blocks 0 \
  --factor-pminus1-bound 0 --factor-rho-steps 0 \
  --factor-lehman-multipliers 400 --factor-lehman-squares 200000   # -> method "lehman"

python geniustree.py 839002517 --no-catalog --sieve-index-limit 0 \
  --factor-fermat-steps 0 --factor-progression-blocks 0 --factor-sum-blocks 0 \
  --factor-pminus1-bound 0 --factor-rho-steps 0 \
  --factor-pplus1-bound 64                                          # -> method "williams_pplus1"
```

A multiplier, square-test or smoothness-bound stop is a budget outcome, not a
claim that no such factor exists. These are classical bounded fallbacks; neither
adds a new general factoring exponent.

### Verification and classical references

```sh
python check_factor_portfolio.py
python check_missing_sum.py
python check_split_sum.py
python check_factor_techniques.py     # one RSA per technique: isolated stage, default/strong, weak scan
python check_crossings.py
python check_residues.py
python check_progression_fibers.py
```

The new checks compare masks and reported intervals against independent
enumeration, verify integer products, exercise p-1 saturation recovery, and
check budget boundaries. Large exact-hint and close-integer tests establish
integer handling only. Their known-factor windows are not counted as blind
RSA discoveries. [Raw verification receipts](../../artifacts/solver-strength/verification.json)
and [benchmark reproduction](../../artifacts/solver-strength/#reproduce-the-fixed-fixtures)
are included.

The classical fallbacks follow [Brent's Pollard-rho improvement](https://maths-people.anu.edu.au/brent/pub/pub051.html)
and [Pollard p-1 as described in the SymPy reference](https://docs.sympy.org/latest/modules/ntheory.html#sympy.ntheory.factor_.pollard_pm1).
The optional sieves follow R. S. Lehman, "Factoring large integers",
*Math. Comp.* **28** (1974), 637–646, and H. C. Williams, "A p+1 method of
factoring", *Math. Comp.* **39** (1982), 225–234. Their proper-split,
budget-cap, Lucas-ladder, integer-sixth-root and public-API regressions are
in `check_factor_portfolio.py` alongside the existing backends.
The CRT reporter's prior art and costs are documented in the
[existing residue-lifts companion](../residue-lifts/README.md#split-crt-correctness-and-costs).
The complementary stages are the textbook [Lenstra elliptic-curve method](https://doi.org/10.2307/1971363)
(Montgomery-form curves and the [Suyama parametrization](https://doi.org/10.1090/S0025-5718-1987-0866113-7)),
[Williams' p+1 method](https://doi.org/10.1090/S0025-5718-1982-0669004-2), and the
classroom quadratic sieve already in `../tooth-midpoint/`. They are standard
classical algorithms, not new factoring results, and nothing here adds a
number-field sieve or claims a new general factoring exponent: a balanced RSA
modulus remains out of reach of this bounded portfolio.
No ECM, quadratic sieve, NFS, or new general factoring exponent is added here.
## Actual bounded factor recovery

`solve.py` is the direct recovery entry point. It returns a verified proper
factor pair, a prime only when the divisor range has been exhausted, or an
explicit bounded-search outcome. It does not build the feature catalogue.

```python
from solve import solve, SolverBudget

result = solve(47897)
assert result["status"] == "factored"
assert (result["p"], result["q"]) == (227, 211)
assert result["p"] * result["q"] == 47897
```

From the repository root:

```sh
python3 problems/rsa/code/atlas-maps/solve.py 47897 --measure
python3 problems/rsa/code/atlas-maps/run_challenges.py --cpu 0
python3 problems/rsa/code/atlas-maps/check_factor_solver.py
```

Choose an allowed CPU or omit `--cpu`. The challenge runner reads the exact
integers in [challenges.txt](../../challenges.txt), verifies every returned
proper split, and stops at the first success. The [input provenance, completed
runs, validation, and costs](../../artifacts/challenge-solver/) are archived
separately from the generated controls.

The recovery portfolio checks trivial and supplied divisor candidates, a
bounded adaptive CRT sum window, multiplied Fermat windows, Pollard p−1, and
Brent rho. The multiplier path applies the existing residue masks to
`A*A - 4*k*N`, including even squarefree multipliers; exact square and gcd checks
decide actual factors. No rounded hint or factor label is generated from an
answer table. A caller may explicitly supply a `hint` object to use the proved
rounded-hint decoder.

`SolverBudget` declares trial, raw sum-position, survivor, p−1, global rho,
multiplier, and hint-candidate limits. The default is finite and deterministic.
`measure=True` adds actual timing and residue-index memory measurements;
`deadline` is an optional absolute `time.perf_counter()` deadline, checked
cooperatively between operations. Helper preprocessing has additional explicit
size limits. A budget limits its named work, not every machine instruction.

For a sum continuation, retain the same `N`, declared interval, and returned
`next_sum`. Its inclusive position has not yet been ruled out. The accompanying
`coverage` states the exact contiguous prefix checked during that call.
`run_challenges.py --resume-sums previous.json` resumes these sum cursors and
disables the already-run trial, multiplier, p−1, and rho searches. A completed
finite window excludes that window; an unsuccessful rho or p−1 attempt supplies
no comparable interval exclusion.

`geniustree.solve(N)` retains the canonical atlas API above. After its original
portfolio returns `unknown`, an ordinary default call adds the adaptive sum
and multiplier searches. This supplemental default disables duplicate trial,
p−1 and rho work. A caller supplying `factor_options` or `sum_window` retains
the explicitly selected search budgets unless new recovery controls are also
supplied. `factor_search=False` disables the portfolio and this fallback.

`geniustree.solve(N, factor_only=True)` is the direct core mode, equivalent to
`solve.py`; it omits the catalogue and the legacy portfolio. `recovery_budget`,
`next_sum`, `rounded_hint`, `recovery_measure`, and `recovery_deadline` expose
its controls. In a full profile these controls request an additional recovery
stage, after the existing portfolio. The detailed outcome is retained under
`factorization.residue_recovery`. The two budget objects are separate, and a direct-core call
rejects legacy `factor_options` rather than ignoring them.

The direct core returns descending `[p, q]` with `p*q == N` and both factors
proper. The canonical full profile preserves its ascending factor order.
Both describe exact splits; primality of the two entries is not implied.
The direct core is deterministic when both timing measurements and deadlines
are disabled; the canonical profile retains its existing timing and cache
telemetry.

## Factoring strategies, the general method, and a C port

Alongside the verified `solve`/`factor_portfolio` above, `strategies.py`,
`squfof.py`, and `generalized.py` collect the classical single-equation methods
and the general template they share. All are standard, exact, and verified; none
changes the fundamental reach — balanced semiprimes of hundreds to thousands of
bits (RSA-sized) remain out of reach of every method here, which is why the
repository's challenge trials find no such factors.

- **`strategies.py`** — an escalating-ladder dispatcher (`factor(n)`) over
  trial division, auto-bounded Fermat on the atlas square sieve, **SQUFOF**
  (`squfof.py`, Shanks' square forms — walks the form cycle of `k·N`), Pollard
  rho (Brent), Pollard `p−1`, **ECM** (`ecm.py`, Lenstra — varying elliptic-curve
  group orders, the medium-factor backend), **Hart's one-line**, Lehman, and the
  **Quadratic Sieve** (`quadratic_sieve.py` single-polynomial, `mpqs.py`
  multiple-polynomial — the sub-exponential tier, factoring balanced semiprimes
  to ~128–140 bit that no other method here reaches), with a perfect-power test
  and Miller–Rabin recording per-factor certainty.
  `bench_ecm.py` benchmarks ECM; `bench_methods.py` shows QS as the sole solver on
  balanced inputs where rho/SQUFOF fall out of reach.
- **`generalized.py`** — **the general method**: a congruence of squares from a
  *screened quadratic relation* `R(t)=A·t²+B·t+C` (`screened_square_scan`), with
  Fermat (difference `t²−N`), Lehman (`t²−kN`), **Euler** (sum `N−t²`, the ℤ[i]
  norm), and **Eisenstein** (cubic `4N−3t²`, the ℤ[ω] norm) as instances, plus a
  `kth_power_residue_scan` for higher degrees. [STRATEGIES.md](STRATEGIES.md)
  documents the taxonomy, the degree→Number-Field-Sieve and `p±1`→cyclotomic→ECM
  axes, and why hyperoperations have no factoring analogue.
- **Benchmarks** — `bench_challenges.py` (integrated dispatcher on
  `challenges.txt`) and `bench_methods.py` (per-equation head-to-head), with
  recorded `challenges-benchmark.json` / `methods-benchmark.json`.
  `check_strategies.py` validates every strategy against brute force or a trusted
  reference (sieves never drop a genuine square; no strategy returns a
  non-divisor).
- **[`c/`](c/)** — a native C port for word-size inputs (`N < 2⁶³`) using
  **Montgomery multiplication**, **8–26× faster** than the Python `factor()` on
  identical inputs and cross-checked 300+/300+ against it. `make -C c bench`.

## Residue crossings

`solve(N)["crossings"]` returns 31 default residues, 13 Kronecker symbols, an order-three character modulo 7, a Lucas sequence pair, and evidence about sums of two squares. For distinct odd primes with `N = p*q`, it also gives the possible values of `(p + q) % 8`. The proof covers any fixed modulus. [Paper and proof](../../papers/residue-crossings/) · [PDF](../../papers/residue-crossings/paper.pdf)

| Input | Two-square evidence | Factor residues mod 4 | Factor sum mod 8 |
| --- | --- | --- | --- |
| 65 | 1² + 8² | 1, 1 | 2 |
| 321 | 3 divides 321 and is coprime to 107 | 3, 3 | 6 |
| 53,357 with both search budgets set to zero | Unknown | 1, 1 or 3, 3 | 2 or 6 |

```python
from geniustree import solve

data = solve(65, crossing_moduli=(12, 128, 1000), lucas_probe=(3, 2, 5))["crossings"]
print(data["residues"])                                      # {'12': 5, '128': 65, '1000': 65}
print(data["lucas"]["U_mod_N"], data["lucas"]["V_mod_N"])    # 31 33
print(data["two_squares"]["witness"])                        # (1, 8)
print(data["under_distinct_odd_prime_promise"]["possible_sum_mod_8"])  # [2]
```

The equivalent command is `python geniustree.py 65 --crossing-modulus 12 --crossing-modulus 128 --crossing-modulus 1000 --lucas 3 2 5`. The default Lucas probe uses Fibonacci parameters `(1, -1)` at index `N - Kronecker(5,N)`. Its output is the pair of residues `U_mod_N, V_mod_N`. Selecting a custom index works for even moduli and for zero or negative recurrence parameters.

`two_squares.value` is a fact about the input integer. A positive result includes coordinates. A negative result includes a congruence obstruction, a coprime divisor that is 3 modulo 4, or an exhausted **complete** coordinate search. The default tries at most 32 coordinates. An inconclusive prefix returns `None` (JSON `null`). Use `two_square_steps=k` or `--two-square-steps k` to set the cap, and `two_square_steps=None` or `--two-square-all` to allow a full search. A full scan can visit 1 + floor(√(N/2)) coordinates.

`under_distinct_odd_prime_promise` gives the unordered prime residue pairs, the sum modulo 4, candidate sums modulo 8, and possible signed, ordered representation counts. Its conclusions require the stated prime-pair promise. A known proper divisor can settle this conditional label even when the unconditional two-square value is still unknown. A disproof recognized by this check yields `None`.

`order_3_character_mod_7` is `(N % 7)**2 % 7`. The distinct question of cubing modulo the input is addressed by `cubing_under_minus3_promise`, which reuses the existing modulo-3 label for primes greater than 3. It gives possible kernel sizes and reports whether **every** unit is a cube when the data decide this. For example the kernel sizes at 55, 35 and 91 are 1, 3 and 9.

Run `python check_crossings.py` from this directory. It uses the standard library, independent prime-field recurrences and an enumeration of lattice points. The recorded run on CPython 3.12.14, x86-64 Intel Xeon Platinum 8573C, took 0.916 s wall time with 17,324 KiB peak RSS. It covered 30,690 residue checks, 12,870 character checks, 1,000 two-prime Lucas checks, 8,200 signed Kronecker checks, and the two-square decision on every integer from 2 through 1,000.

On the same host, at `N=65`, the new observations took 15.64 μs per warm evaluation reusing the existing atlas evidence. The full `solve(65, sieve_index_limit=0)` call took 28.76 ms per warm evaluation. These are medians of five batch means, with 1,000 calls per batch for the crossings and 25 for the full call. The compact crossing JSON occupied 818 UTF-8 bytes. The new computations build and store no index. The six cost fields for general inputs are in `profile["costs"]["crossings"]`. New catalogue records follow the previously published records.

## The fixed −3 observation

`solve(N)` computes the original public atlas profile from an integer `N >= 2`. Its `minus3` entry tests the fixed residue −3 and supplies information about the two factors under the promise that they are distinct primes greater than 3. The result also refines the modulo-3 factor-sum chart and supplies two public catalogue records. Earlier catalogue IDs retain their order.

From this directory, run `python geniustree.py 91` for the full JSON profile, or call the same entry point from Python.

```python
from geniustree import solve

profile = solve(91)
observation = profile["minus3"]
print(observation["representations"])   # [(9, 1), (6, 5)]
print(observation["factor_pair"])       # (7, 13)
print(profile["unit_charts"]["3"]["possible_sum_residues_under_semiprime_promise"])  # [2]
```

| Input | Evidence | Possible values of (p + q) mod 3 under the promise |
| --- | --- | --- |
| 91 | Two norm representations. Their determinant has gcd 13 with 91. | 2 |
| 55 | The complete norm sector is empty. | 1 |
| 35 | The product is 2 modulo 3. | 0 |
| 52,891 with zero norm blocks | The bounded tests give no witness. | 1 or 2 |

The standard-library tangent-line search visits up to 256 blocks by default. Set `minus3_blocks=None` or pass `--minus3-all` to cover the entire sector. Set `minus3_blocks=k` or pass `--minus3-blocks k` for a different cap. The scan records the number of blocks visited, the size of the full grid and whether it finished. A partial scan can certify a positive result. An empty partial scan with no other certificate returns `unknown`. When available, a previously found small divisor or a nonidentity cube root of unity can settle the promised residue class.

For the paper’s lattice search, pass `minus3_multiplicity=m` or `--minus3-multiplicity m` with SymPy installed. The cap counts top-level blocks. The lattice engine can subdivide each block and reports the number of reductions. For fixed m the full-search exponent is (m+1)/(4m+2). The fourth-root theorem chooses m growing with log N. The sixth-root reductions in the paper have separate input assumptions.

The `under_semiprime_promise` fields describe the factors only under the stated promise. The solver accepts other integers and reports `outside_domain` when it can disprove the promise. A returned `factor_pair` is a verified proper split. A returned `sqrt_minus3_mod_N` is an explicit modular square root. The branch and cost are recorded even when the solver returns `unknown`.

Run `python check_minus3.py` with SymPy to verify the two backends, all pairs of distinct primes between 5 and 511, and the public CLI’s underlying API. [Paper](../../papers/eisenstein-arcs/paper.pdf) · [Reproduction and raw results](eisenstein/README.md)

## Sum and gap residues

The same entry point returns the 75-row atlas one product at a time. For primes 3, 5, 7, 11, 13, 17 and 19, `sum_gap_residues` supplies the product class, possible signed sums and gaps, and possible squared sums. A divisible modulus can also yield `exact_under_distinct_prime_promise`. Each chart includes zero square roots in its tests. The `unit_charts` field continues to cover all odd primes through 199. The optional inclusive `sum_window` lists candidates in increasing order.

~~~python
from geniustree import solve

profile = solve(47897, sieve_index_limit=0, sum_window=(430, 446))
print(profile["sum_gap_residues"]["5"])
# {'product_residue': 2, 'sum_residues': [2, 3], 'gap_residues': [1, 4], 'sum_square_residues': [4]}
print(profile["sum_window"]["compatible_sums"])  # [438]
~~~

The CLI accepts `python geniustree.py 47897 --sieve-index-limit 0 --sum-window 430 446`. To stream a large interval without retaining its output list, import `candidate_sums` from `residues`. A candidate sum yields factors when its integer discriminant passes the square, parity and product checks. [Proof](../../papers/sum-residues/) · [Tables, six-part cost records and reproduction](../../artifacts/sum-residues/)

## Sharp power-sum residues and higher/lower search

For any positive degree, `solve(N)["power_sum_congruences"]` gives the largest modulus coprime to N on whose local product equation the sum of the two kth powers is constant. Degree one and degree two are computed by default. The degree-two row also yields the squared sum and gap. The public formula, the 480-row table, its minimal period, and the saturation proof for all degrees at a fixed prime are in the [paper](../../papers/power-sum-fibers/paper.pdf). Per-input evidence and [reproduction commands](../../artifacts/power-sum-fibers/) accompany the implementation.

```python
from geniustree import solve

profile = solve(77, power_degrees=(1, 2, 6))
print(profile["power_sum_congruences"]["squared_factor_coordinates"])
# {'modulus': 5760, 'sum_squared': 324, 'gap_squared': 16}

profile = solve(577208518057, tooth_bounds=(2**19, 2**20 - 1), tooth_trace=True,
                sieve_index_limit=0, minus3_blocks=0, two_square_steps=0)
search = profile["tooth_search"]
print(search["pair"], search["certified_steps"], search["square_tests"])
# (687473, 839609) 18 0
```

The CLI accepts repeatable `--power-degree K` and optional `--tooth-bounds LOW HIGH`, `--tooth-max-blocks H`, `--tooth-max-squares Z`, and `--tooth-trace`. The tooth call receives N and the public promise LOW ≤ q < p ≤ HIGH. A factor result verifies order, bounds and multiplication. A block or square budget can yield an abstention. The block budget covers the entire input and the square budget covers the entire binary search. `half_sum_positions` counts the original integer interval, `projected_cells` counts positions after the chosen progression prefix, and `blocks` counts the blocks actually screened. Public-bound square roots, modular work and the final product check are outside the candidate-square counter and included in elapsed time.

For the residue measurement alone, `from power_congruences import quadratic_residues` and `quadratic_residues(N)` return the triple (modulus, squared sum, squared gap). For the search alone, `from progression_fibers import search_progressions` and `search_progressions(N, LOW, HIGH)` use the same implementation invoked by the profile.

## Bounded streaming sum extraction

The optional `sum_search_window` uses the existing prime-square, dyadic and
progression screens in a bounded-memory search. It verifies every returned pair
and returns `unknown` when a block or exact-square budget interrupts the search.

```python
profile = solve(47897, sieve_index_limit=0, minus3_blocks=0,
                two_square_steps=0, sum_search_window=(430, 446))
assert profile["sum_search"]["pair"] == (211, 227)
```

The CLI flags are `--sum-search-window LOW HIGH`,
`--sum-search-max-blocks` and `--sum-search-max-squares`. The API budgets are
`sum_search_max_blocks` (default 4096) and `sum_search_max_squares` (default 10000).
An explicit window triggers this new optional search. Existing `sum_window`
continues to return its local residue list.

The output records setup, online and exact-verification time, shared index
construction and diagnostics, and a conservative excluded prefix when no factor
is returned. The caller must supply an interval; an exhausted interval excludes
only factor sums inside it. A factor-size or ratio promise is needed to conclude
that an interval contains every possible sum.

[Complete API and six-part costs](../missing-sum-extraction/) ·
[Replay, improvements and challenge records](../../artifacts/missing-sum-extraction/) ·
[Full proofs](../../artifacts/missing-sum-extraction/proofs.md)


## Bounded factor-search portfolio

`solve(N, factor_search=True, factor_plan=FactorPlan())` selects this streaming
portfolio and stops at a verified proper pair. `solve(N)` retains the current
upstream profile, its default portfolio and optional HH/recovery attachments.
The portfolio combines explicit sum windows, adaptive residue prefixes, public
odd multipliers and bounded p−1/p+1/ECM attempts. Its result records actual work,
budgets, index configuration and all six cost fields; unknown is not a primality
certificate. See [the API](../missing-sum-extraction/#integrated-factor-search),
[completed measurements](../../artifacts/missing-sum-extraction/solver-progress.md),
and [complete proofs](../../artifacts/missing-sum-extraction/solver-proofs.md).

## Optional Harvey–Hittmeir residue window

`hh_window=(a, b, m, sigma, i_start, i_stop)` adds a finite weighted-sum sieve and exact factor recovery to `solve(N)`. For `u = a*q + b*p`, the declared row must satisfy `a*N = b*sigma**2 (mod m)`, with nonzero signed integer coefficients `a, b`, `m >= 1`, and both `N` and `sigma` coprime to `m`. It computes

\[
\tau=(aN\sigma^{-1}+b\sigma)\bmod m^2,\qquad
u_i=\tau+m^2i,\qquad i_{\rm start}\le i<i_{\rm stop}.
\]

The inverse is taken modulo `m**2`; when `m=1`, `tau=0`. The window is **half open in the index `i`**, and negative indices are allowed. A true weighted sum belongs to this row when `p = sigma (mod m)`; the caller must also choose a window containing its index.

This example disables the optional prime index, norm-block scan, and two-square coordinate scan, then inspects the requested weighted-sum window:

```python
from geniustree import solve

profile = solve(
    47897,
    sieve_index_limit=0,
    minus3_blocks=0,
    two_square_steps=0,
    hh_window=(1, 8, 15, 2, 0, 20),
)
print(profile["hh_window"]["tau"])         # 2
print(profile["hh_window"]["candidates"])
# [{'i': 9, 'weighted_sum': 2027, 'factor_pair': (211, 227)}]
print(profile["hh_window"]["skipped_primes"])  # [3, 5]
```

The CLI accepts `--hh-window A B M SIGMA START STOP`. From this directory, the equivalent call is:

```sh
python geniustree.py 47897 --sieve-index-limit 0 --minus3-blocks 0 --two-square-steps 0 --hh-window 1 8 15 2 0 20
```

The default square-flag index covers the odd primes from 3 through 31. For each fresh prime, the sieve checks membership in the exact local set `{a*y + b*x : x*y = N}` modulo that prime. When both coefficients are nonzero modulo the prime, this is the discriminant-square condition; zero squares are included. Explicit branches handle vanishing coefficients, where the discriminant condition alone can admit extra residues.

Primes dividing `m**2` are skipped because the stationary relation already forces `u_i**2 - 4*a*b*N = 0 (mod m**2)` for every index in the row. This skip adds no rejection. Masks for fresh primes depend on the row's coefficients and offset, so one row's mask cannot safely serve as a universal baby-step mask.

For multiple rows or inputs, use the standalone API to reuse the same square-flag index and stream candidates:

```python
from hh_sieve import build_index, cost_record, prepare

index = build_index()  # Reusable, input-independent square flags.
row = prepare(47897, 1, 8, 15, 2, index=index)
for candidate in row.candidates(0, 20):
    print(candidate.index, candidate.u, row.recover(candidate.u))
# 9 2027 (211, 227)

ledger = cost_record(row, 0, 20)
```

Pass `index=index` to later `prepare` calls to reuse it. Each `solve` invocation currently builds its own small index. `recover(u)` supports signed coefficients and checks the integer square, parity, both root assignments, coefficient divisibility, proper positive factors, and exact product. A returned pair is a verified split; primality is not tested. `solve` retains the surviving candidate list, whereas `row.candidates` streams it.

`profile["costs"]["hh_window"]` and `cost_record(row, start, stop)` provide all six cost fields: build, setup, online scan, verification, retained index, and peak storage. `cost_record()` without arguments supplies generic bounds. Elapsed times and traced peak memory remain unmeasured unless supplied explicitly; the standalone verifier records those measurements and the shared-index cost amortized over distinct inputs.

Run `python check_hh_sieve.py` from this directory to reproduce the independent local-mask enumeration, stationary-row redundancy checks, signed recovery checks, and row-specific-mask counterexample. The recorded larger-integer cohort uses known factors to select its rows and short windows, so it tests witness survival and arithmetic correctness. The `hh_window` API checks its declared row and window; an empty result does not establish primality or exclude factors elsewhere. Automatic global row coverage is supplied by the separate [completed `hh_cover` path](#completed-hh-covering-search-from-n). The companion `check_hh_counts.py` independently cross-checks the sieve's survivor counts against a from-scratch image enumeration and the Residue Engine cardinality formula over small inputs and the public RSA-100/280/2048 windows (counting only): the recorded run matched 408 window comparisons and 1,126 cardinality checks. These finite-window checks do not demonstrate an unknown-RSA attack or claim a new factoring exponent.

[Proof and scope](../../papers/sieve-barriers/) · [PDF](../../papers/sieve-barriers/paper.pdf) · [Verification and six-part cost records](../../artifacts/hh-sieve/verification.json)

## Shared filters and batched collisions

`solve(N, hh_batch=request)` accepts multiple supplied stationary rows and one half-open index window. Every row is an `(a, b, m, sigma)` tuple satisfying the conditions above. `mode="filter"` shares local predicate evaluation; `mode="collision"` uses exact modular product/remainder trees to find collisions and extract factors by gcd.

```python
from geniustree import solve

request = {
    "rows": [(1, 2, 3, 1), (2, 1, 3, 1)],
    "window": (3300, 3400),
    "primes": (5, 7),
    "mode": "collision",
    "beta": 2,
    "align": "auto",
}
profile = solve(
    100160063,
    sieve_index_limit=0,
    minus3_blocks=0,
    two_square_steps=0,
    hh_batch=request,
)
print(profile["hh_batch"]["factor_pair"])  # (10007, 10009)
print(profile["hh_batch"]["via"])          # batch_gcd
ledger = profile["costs"]["hh_batch"]
```

The request requires `rows` and `window`. Primes default to `(3, 5)`, and the default mode is `filter`. Filter options are `strategy="aligned"`, `"raw"`, or `"individual"`, and `recover=True` or `False`. With recovery disabled, the result retains shared group indices and row slices without expanding all candidate incidences. Collision options are `beta=2` and `align="auto"`, `True`, or `False`; collision rows must share `N`, `m`, and the configured prime index.

### Standalone shared filtering

```python
from hh_sieve import prepare
from hh_batch import build_batch_index, prepare_batch

index = build_batch_index((5, 7))
rows = [prepare(100160063, *spec, index=index.residue_index)
        for spec in [(1, 2, 3, 1), (2, 1, 3, 1)]]
batch = prepare_batch(rows, 3300, 3400, index=index, strategy="aligned").scan()
stats = batch.statistics()
print(stats["shared_group_candidates"], stats["row_candidate_incidences"])
```

| Filter strategy | Work shared |
| --- | --- |
| `individual` | The same exact mask scanner runs separately for every row. |
| `raw` | Rows with identical index masks share one scan, including rows with different progression steps. |
| `aligned` | CRT phases center the masks; matching centered masks share scans of the union of shifted row intervals. |

Aligned filtering skips gaps between shifted intervals and clips each row back to its original window. `batch.row_indices(row_id)` returns original indices. `batch.recover()` expands row-candidate incidences and applies exact per-row recovery. Shared group candidates and expanded incidences are different quantities: sharing predicates does not eliminate the latter verification work.

### Standalone collision and order guard

```python
from hh_collision import collide, order_guard

result = collide(rows, 2, 3300, 3400, align="auto")
print(result["factor_pair"], result["via"])  # (10007, 10009) batch_gcd

guard = order_guard(1_000_000_007, 5, 1_048_576)
print(guard["status"])  # certified
```

The guard computes the exact product `prod(alpha**i - 1, i=1..H) mod N` in rectangular polynomial blocks. An invertible product certifies that the order exceeds `H` modulo every prime factor of `N`; otherwise the routine can return a proper factor, a nonunit base, or a period at most `H`. The collision stage uses this guard before removing global matches. `small_order` requires another base. For `hh_batch` or a standalone call with caller-supplied rows, `exhausted` describes only those rows and their window; primality certification requires the complete coverage supplied by [the `hh_cover` driver](#completed-hh-covering-search-from-n).

Automatic collision planning compares a declared candidate-enumeration and order-span proxy for raw and aligned grouping. This proxy is a planning heuristic, not a runtime guarantee. Candidate generation compiles a CRT residue list only when its size does not exceed the direct union scan; otherwise it scans that union. A large CRT phase span remains relevant to the order guard even when the intervening gaps contain no candidate work.

Both `hh_batch` modes return six-part cost ledgers, including preparation of caller-supplied rows in the `solve` wrapper. The filter ledger uses conservative schoolbook bounds. The collision ledger retains the integer multiplication cost `M_int` and distinguishes abstract fast-arithmetic bounds from executed Python measurements. The implementation uses exact Kronecker packing and monic polynomial division over `Z/NZ`; it uses generic multipoint evaluation rather than the specialized geometric evaluation from the published HH bound.

In the controlled 120-row residue-class cohort, phase alignment reduced the recorded predicate-query time by about **15.25×** and setup/query/recovery time by **1.93×**; the 230,400 expanded incidences were unchanged. Those measurements included tracing overhead. In the final separate untraced guard run, the blocked method was **1.619×** faster at `H=1,048,576` and slower at the three smaller tested sizes. The largest separate memory pass used 970,418 traced bytes for the blocked guard versus 200 for the linear product. These are measurements of the declared finite workloads, with a time–memory tradeoff.

`check_hh_batch.py` and `check_hh_collision.py` reproduce the independent oracles and recorded workloads. The `hh_batch` and standalone collision APIs use the rows and window supplied to them. The [completed `hh_cover` path](#completed-hh-covering-search-from-n) adds N-only generation of a covering lattice family and a sufficient window. Neither interface claims a new factoring exponent. [Proofs and algorithm scope](../../papers/sieve-barriers/) · [Batch reproduction, hardware, and cost records](../../artifacts/hh-batch/)

## Completed HH covering search from N

`solve(N, hh_cover={})` generates the Harvey–Hittmeir lattice rows, their offsets, and a sufficient common index window directly from `N` and public parameters, then runs the bounded collision search. The request takes no factors, factor interval, or supplied rows. Generation uses exact integer Gauss reduction, integer roots, and floor/ceiling operations; each row retains its reduction certificate and public source cell.

The optional `hh_window`, `hh_batch`, and `hh_cover` paths run alongside the default factor portfolio and any enabled residue-recovery supplement. Their results and costs stay in their named profile fields; top-level `status` and `factors` describe the full-profile factorization. Set `factor_search=False` or pass `--no-factor-search` to run explicitly requested HH work without the portfolio or supplement. HH modes are full-profile attachments and cannot be combined with `factor_only=True`.

```python
from geniustree import solve

profile = solve(
    100160063,
    sieve_index_limit=0,
    minus3_blocks=0,
    two_square_steps=0,
    hh_cover={},
)
search = profile["hh_cover"]
print(search["status"])       # factor
print(search["factor_pair"])  # (10007, 10009)
ledger = profile["costs"]["hh_cover"]
```

The CLI flag `--hh-cover` selects the same default request:

```sh
python geniustree.py 100160063 --hh-cover --sieve-index-limit 0 --minus3-blocks 0 --two-square-steps 0
```

### Defaults and public source windows

| Request option | Default |
| --- | --- |
| `m` | `1` |
| `m0` | Exact `ceil(N**(1/5))` when `m=1` |
| `partition` | `"unfiltered"` |
| `narrow` | `True` |
| `skip_empty` | `True` |
| `primes` | `(3, 5, 7, 11)` |
| `bases` | `(2, 3, 5, 7, 11)` |
| `max_rows`, `max_intervals`, `max_babies` | `50_000` each |
| `max_modulus` | `100_000`, bounding `m` |
| `max_index_cells` | `65_536`, bounding the sum of distinct configured primes |

When `m` is changed and `m0` is omitted or `None`, the wrapper chooses `max(1, ceil(ceil(N**(1/5))/m))`, with both ceilings computed exactly. Explicit `m0` must be positive. These are public parameter choices; the default does not implement the paper's optimized logarithmic parameter selection.

The common progression step is `m*m`. Each row has its own offset `j` and candidates `u = j + m*m*i` on the half-open interval `[0, 2*lambda + 1)`, where `lambda` is the least integer satisfying `lambda**2 * (m*m0)**3 >= 16*N`. The adapter stores this actual `j` in `.tau` and its residue modulo `m*m` in `.canonical_tau`. It supports signed coefficients and the zero-coefficient axis rows that the lattice construction can produce. Recovery verifies a proper positive split and its exact product; the two returned factors need not be prime.

`source_window(row, common_window)` in `hh_cover_solver.py` narrows a row using the continuous extrema of `a*N/x + b*x` over its public source cell. It uses the first and last eligible integers in that cell and, when applicable, the interior critical point `x*x = a*N/b`. All bounds are rounded with exact integer arithmetic. These endpoints are generated from the cell and its congruence class, not from a known factor. `skip_empty=True` removes only cells with no integer `2 <= x < sqrt(N)` in the required residue class. Both steps preserve every actual factor witness.

The default `partition="unfiltered"` uses one shared baby list over the union of these narrowed row intervals. Per-row residue masks are built only for the optional hierarchy; the configured primes still supply validated-prime and gcd prechecks in the default path. The narrowing metadata reports row-position totals, union positions, empty windows, and the largest remaining row window.

### Optional certified union hierarchy

Use `hh_cover={"partition": "hierarchy"}` to enable `hh_partition.py`. It compiles the row masks in the common index coordinate, sorts identical signatures, and chooses cuts of a fixed balanced hierarchy. Each node can retain a union mask, split into children, or use its shared unfiltered list. Local unions may admit extra candidates but preserve each member row's witness.

For the original common window length `J`, its certificate bounds total baby entries by `J` and the declared residue-preparation units plus candidate upper bound by `J + 1`. The certificate appears in `search["collision"]["metrics"]["partition_certificate"]` when a collision stage runs. Mask compilation, sorting, unions, interval arithmetic, order certification, and polynomial work are additional charged costs. This list-work bound is not an overall runtime guarantee or a claim that hierarchy planning is faster than the default shared list.

### Results, limits, and accounting

| `search["status"]` | Meaning |
| --- | --- |
| `factor` | A proper positive factor pair was found and its product checked. |
| `prime` | A direct prime precheck succeeded, the complete pruned cover is empty, or complete covering collisions exhausted under a certified order guard. |
| `order_search_incomplete` | The declared finite base list found neither a factor nor the certificate needed for exhaustion; there is no primality conclusion. |
| `resource_limit` | A declared resource budget prevented completion; there is no primality conclusion. |
| `parameter_not_coprime` | `N` divides the requested `m`; select a coprime modulus such as `m=1`. A proper modulus gcd is returned as a factor instead. |

The driver handles even inputs and perfect squares before interpreting covering exhaustion. For every other composite, its least prime divisor lies strictly below `sqrt(N)` and has a covering row, even when its cofactor is composite. The order guard and exact collision processing preserve that witness. Consequently the `prime` result does not require a semiprime promise. The `via`, `coverage`, `base_attempts`, and `complete_cover_generated` fields distinguish the actual route to the result; direct prechecks need not generate a cover.

The row and interval caps are checked during generation. `max_babies` bounds the original common window length `J` before optional narrowing, so it can stop a request even when narrowed lists would be smaller. `max_modulus` also bounds the separate residue scan, and `max_index_cells` bounds reusable square-flag payload. Set an individual cap to `None` explicitly to remove it. A cap never turns a partial batch into complete coverage, and these size budgets are not wall-clock limits.

`profile["costs"]["hh_cover"]` contains build, setup, online, verification, index-storage, and peak-storage fields, with stage timings. Setup charges `C = phi(m)*T` inspected source cells, including cells skipped as empty, as well as the `R` emitted lattice rows; pruning does not erase the inspection cost. It also charges exact narrowing, mask preparation, repeated planning, and guards. Unavailable partial counts after a resource stop are `None` (JSON `null`). The amortization variable `Q` counts distinct input integers. Finite base attempts supply no general efficient order-finding construction, and this implementation claims no new factoring exponent.

### What the actual-row representation theorem proves

For `K=m*m0 = N**(kappa+o(1))`, with fixed `0 < kappa < 1/3` and a polynomially bounded fresh modulus coprime to `m*N`, the paper proves a lower bound for completely constructing the declared actual-HH representation: explicit records for every nonempty source cell, plus explicit baby-index lists retaining all locally accepted candidates after exact source-cell narrowing. It requires at least

\[
N^{\max\{\kappa,\,1/2-3\kappa/2\}-o(1)}\ge N^{1/5-o(1)}
\]

record operations in that model. The proof survives shared lists, translations, row partitions, and sound union masks. Its scope excludes factor-finding runs that exit early, separate treatment of the axis region, compressed or implicit representations, and other covering constructions. It is a representation-construction lower bound, not a hardness theorem for unrestricted factoring.

[Covering proofs and representation theorem](../../papers/sieve-barriers/) · [Coverage verification, benchmarks, and cost records](../../artifacts/hh-cover/)

