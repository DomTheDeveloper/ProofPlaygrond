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
| `pminus1_bound` | 1000 | Stage-one prime-power plan, using bases 2 and 3 |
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
The CRT reporter's prior art and costs are documented in the
[existing residue-lifts companion](../residue-lifts/README.md#split-crt-correctness-and-costs).
The complementary stages are the textbook [Lenstra elliptic-curve method](https://doi.org/10.2307/1971363)
(Montgomery-form curves and the [Suyama parametrization](https://doi.org/10.1090/S0025-5718-1987-0866113-7)),
[Williams' p+1 method](https://doi.org/10.1090/S0025-5718-1982-0669004-2), and the
classroom quadratic sieve already in `../tooth-midpoint/`. They are standard
classical algorithms, not new factoring results, and nothing here adds a
number-field sieve or claims a new general factoring exponent: a balanced RSA
modulus remains out of reach of this bounded portfolio.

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
