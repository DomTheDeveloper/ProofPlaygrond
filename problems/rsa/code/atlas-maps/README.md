# The semiprime atlas solver

## End-to-end factorization: strategies, challenges, and benchmarks

The charts below are *public* projections and *promise-bounded* certificates.
`strategies.py` adds an opt-in end-to-end factorizer that actually factors an
arbitrary `N >= 2` with no bounds promise, built on and extending the atlas
half-sum sieve. Research notes, the mathematics, and a further-work roadmap are
in [STRATEGIES.md](STRATEGIES.md).

```python
from geniustree import solve
from strategies import factor

# Opt-in field on the profile (absent unless requested, so the published
# profile is byte-for-byte unchanged by default):
profile = solve(1000003 * 1000037, factor=True)
print(profile["factorization"]["factors"])      # ['1000003', '1000037']

# Or call the factorizer directly:
report = factor(10142789312725007)
print(report["factors"], report["verified"])    # ['100711409', '100711423'] True
```

The CLI gains `--factor`: `python geniustree.py 1001 --factor` appends a
verified `factorization`. Each composite cofactor is split by an escalating
ladder of classical tools — an auto-bounded Fermat scan on the atlas square
sieve (balanced splits, one square test at any size), Lehman's multiplier
search (also sieve-screened), Pollard rho (Brent) and Pollard `p-1` (generic
and smooth factors) — with trial division, a perfect-power test, and
Miller–Rabin recording per-factor certainty. The report logs which tool found
each factor and the work it did.

The ladder also includes **SQUFOF** (`squfof.py`, Shanks' square forms — a
different equation: square forms on the continued-fraction cycle of `k·N`), with
Hart's one-line and Euler's sum-of-squares method in `generalized.py`.
`generalized.py` also states **the general method** these share — a congruence
of squares from a screened quadratic relation `R(t)=A·t²+B·t+C` — with Fermat,
Lehman, Euler and Hart as instances of one `screened_square_scan`. The research
notes, taxonomy, and measured trade-offs are in [STRATEGIES.md](STRATEGIES.md).

`challenges.txt` is a verified challenge set (edge cases, prime powers,
balanced 32–257 bit, sized-gap Fermat, unbalanced/rational ratios,
small-factor, SQUFOF-band balanced, smooth-`p-1`, and multi-factor). Run
`python bench_challenges.py` (optionally `--json out.json`, `--max-bits B`) to
measure time, winning method, sieve/search work, and correctness per input
(`challenges-benchmark.json` is a recorded run, all solved and verified);
`python bench_methods.py` is the per-equation head-to-head
(`methods-benchmark.json`). `python check_strategies.py` validates every
strategy against brute force or a trusted reference — the sieves never drop a
genuine square, and no strategy ever returns a non-divisor.

For word-size inputs (`N < 2⁶³`), [`c/`](c/) is a native C port of the rho and
SQUFOF kernels with Montgomery multiplication — **8–26× faster than the Python
`factor()`** on identical inputs, cross-checked against it. `make -C c bench`.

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
