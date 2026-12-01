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
missing-sum sieve, Pollard p-1 stage one, and Brent's Pollard-rho variant.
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
  rho (Brent), Pollard `p−1`, **Hart's one-line**, and Lehman, with a
  perfect-power test and Miller–Rabin recording per-factor certainty.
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

## The weighted-sum sieve (stationary HH rows)

`solve(N)` accepts two optional, off-by-default paths that filter *weighted*
factor sums `u = a*q + b*p` rather than only the symmetric `p + q`. They
generalize the missing-sum sieve (the `a = b = 1`, `m = 1` case is exactly
`p + q`) and are the implementation behind the paper
[*Where the Sieve Stops*](../../papers/sieve-barriers/). Both are bounded,
return explicit survivors, and verify every proposed split by exact
multiplication; neither changes any default-schedule result, because they run
only when their parameter is supplied.

For a stationary row (nonzero integers `a, b`; modulus `m ≥ 1`; `gcd(N, m) =
gcd(σ, m) = 1`; and `a·N ≡ b·σ² (mod m)`), every `u` lies in one progression
modulo `m²`, and each fresh prime `ℓ` contributes the exact local image
`{a·y + b·x : x·y ≡ N (mod ℓ)}` as a necessary condition. A supplied half-open
index window is filtered completely; the search makes **no** claim that the
true index is in range, and global row coverage is external.

```python
from geniustree import solve

# a=1, b=8, m=15, σ=2: scan indices [0, 20) of the stationary row.
row = solve(47897, hh_window=(1, 8, 15, 2, 0, 20))["hh_window"]
print(row["candidates"])
# [... {'i': 9, 'weighted_sum': 2027, 'factor_pair': (211, 227)} ...]
```

The equivalent CLI is `python geniustree.py 47897 --hh-window 1 8 15 2 0 20`.
A single declared row and window is a decoder demonstration, not evidence that
such a window is available from `N`. The batched `hh_batch` request shares
residue masks across several rows and runs an exact finite-window collision
stage with a block-product order guard (`hh_batch.py`, `hh_collision.py`):

```python
answer = solve(100160063, hh_batch={"mode": "collision",
    "rows": [(1, 2, 3, 1), (2, 1, 3, 1)], "window": (3300, 3400),
    "primes": (5, 7), "beta": 2})
print(answer["hh_batch"]["factor_pair"])   # (10007, 10009)
```

`hh_batch` is a Python-API option (no CLI flag). A `small_order` result asks
for a different base; `exhausted` means only that the supplied rows and window
were exhausted. The caller supplies the rows and window; no covering row family
is generated and no new factoring exponent is claimed.

### Verification and the candidate-count cross-check

```sh
python check_hh_sieve.py        # exhaustive local masks, a non-reusable-mask
                                # counterexample, and known-factor witness replay
python check_hh_masks.py        # mask orbit/coordinate-class theorems
python check_residue_counts.py  # exact residue-image cardinality formulas
python check_hh_batch.py        # batch==sieve agreement, collision recovery, order guard
python check_hh_counts.py       # candidate-count cross-check (below)
```

`check_hh_counts.py` is an independent candidate-count cross-check. For each
row it confirms the shipped discriminant-mask sieve's survivor count over a
window equals a from-scratch enumeration of the defining image, and that each
fresh prime's accepting-residue cardinality equals the Residue Engine's proved
`(ℓ + legendre(a·b·N, ℓ)) / 2`. It covers small inputs and the public
RSA-100/280/2048 moduli (read from the published
[solver-strength fixtures](../../artifacts/solver-strength/)) over bounded index
windows — **counting only**, with no factorization of those inputs attempted or
implied. The recorded run matched all 408 window comparisons and 1,126
cardinality checks; results are written to
[`artifacts/hh-sieve/count-crosscheck.json`](../../artifacts/hh-sieve/).
