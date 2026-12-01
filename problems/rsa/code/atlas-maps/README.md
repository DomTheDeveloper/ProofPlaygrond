# The semiprime atlas solver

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

Run `python check_hh_sieve.py` from this directory to reproduce the independent local-mask enumeration, stationary-row redundancy checks, signed recovery checks, and row-specific-mask counterexample. The recorded larger-integer cohort uses known factors to select its rows and short windows, so it tests witness survival and arithmetic correctness. This optional attachment does not implement the complete Harvey–Hittmeir search, establish global row coverage, demonstrate an unknown-RSA attack, or claim a new factoring exponent. An empty requested window does not establish primality or exclude factors elsewhere.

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

The guard computes the exact product `prod(alpha**i - 1, i=1..H) mod N` in rectangular polynomial blocks. An invertible product certifies that the order exceeds `H` modulo every prime factor of `N`; otherwise the routine can return a proper factor, a nonunit base, or a period at most `H`. The collision stage uses this guard before removing global matches. `small_order` requires another base; `exhausted` describes only the supplied rows and window and does not certify primality.

Automatic collision planning compares a declared candidate-enumeration and order-span proxy for raw and aligned grouping. This proxy is a planning heuristic, not a runtime guarantee. Candidate generation compiles a CRT residue list only when its size does not exceed the direct union scan; otherwise it scans that union. A large CRT phase span remains relevant to the order guard even when the intervening gaps contain no candidate work.

Both modes return six-part cost ledgers, including external row preparation in the `solve` wrapper. The filter ledger uses conservative schoolbook bounds. The collision ledger retains the integer multiplication cost `M_int` and distinguishes abstract fast-arithmetic bounds from executed Python measurements. The implementation uses exact Kronecker packing and monic polynomial division over `Z/NZ`; it uses generic multipoint evaluation rather than the specialized geometric evaluation from the published HH bound.

In the controlled 120-row residue-class cohort, phase alignment reduced the recorded predicate-query time by about **15.25×** and setup/query/recovery time by **1.93×**; the 230,400 expanded incidences were unchanged. Those measurements included tracing overhead. In the final separate untraced guard run, the blocked method was **1.619×** faster at `H=1,048,576` and slower at the three smaller tested sizes. The largest separate memory pass used 970,418 traced bytes for the blocked guard versus 200 for the linear product. These are measurements of the declared finite workloads, with a time–memory tradeoff.

`check_hh_batch.py` and `check_hh_collision.py` reproduce the independent oracles and recorded workloads. These attachments do not generate a covering family of HH lattice rows, select a globally sufficient window, or establish a new factoring exponent. [Proofs and algorithm scope](../../papers/sieve-barriers/) · [Batch reproduction, hardware, and cost records](../../artifacts/hh-batch/)

