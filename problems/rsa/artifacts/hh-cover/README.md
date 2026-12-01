# N-only Harvey–Hittmeir covering search

By [@domthedeveloper](https://github.com/domthedeveloper), [Dom the Developer](https://domthedeveloper.com).

This attachment generates a complete Harvey–Hittmeir row cover from the integer `N` and public parameters, narrows each row using its public source cell, and runs a guarded modular collision search. It returns a verified factor pair, a certified prime result, or an explicit inconclusive status. Factors, factor windows, and hand-selected rows are not solver inputs.

The accompanying proof establishes an **N^{1/5−o(1)} lower bound for completely constructing a specified explicit representation of the actual covering rows**. Its scope is representation construction. It does not lower-bound executions that find a factor early or general classical factoring.

[Paper (PDF)](../../papers/sieve-barriers/paper.pdf) · [Paper source](../../papers/sieve-barriers/paper.tex) · [Coverage proofs](../../papers/sieve-barriers/coverage-proofs.tex) · [Hierarchy proof](../../papers/sieve-barriers/union-partitions.tex) · [Actual-row representation proof](../../papers/sieve-barriers/actual-row-barrier.tex)

## Run the solver

From the repository root:

```sh
python problems/rsa/code/atlas-maps/geniustree.py 47897 --hh-cover
```

The focused API is available with `problems/rsa/code/atlas-maps` on the Python import path:

```python
from hh_cover_solver import run

result, costs = run(47897, {})
print(result["status"], result["factor_pair"])
# factor (211, 227)
```

The same result is exposed through `geniustree.solve(N, hh_cover={})` as `profile["hh_cover"]`, with its cost ledger under `profile["costs"]["hh_cover"]`. A returned pair is a proper verified split; its members need not both be prime.

The default is `partition="unfiltered", narrow=True`. The hierarchy remains available as `{"partition": "hierarchy"}`. In all seven measured actual covers, it selected the same single unfiltered group as the shared-list baseline and added planning work. The default therefore skips unused per-row mask arrays. The reusable prime flags still support validation and inexpensive gcd checks.

| Public option | Default |
|---|---|
| `m` | `1` |
| `m0` | `max(1, ceil(ceil_nth_root(N, 5) / m))`, evaluated with integer arithmetic |
| `primes` | `(3, 5, 7, 11)` |
| `bases` | `(2, 3, 5, 7, 11)` |
| `max_rows`, `max_intervals`, `max_babies` | `50_000` each |
| `max_modulus` | `100_000` |
| `max_index_cells` | `65_536` |
| `narrow`, `skip_empty` | `True` |

An individual cap can be set to `None` explicitly. The baby cap checks the common HH window before row narrowing, so it can conservatively stop a search whose narrowed union would be smaller. The declared finite base list is not an asymptotically efficient general order-construction algorithm.

| Status | Meaning |
|---|---|
| `factor` | Two integers greater than one multiply exactly to `N`. |
| `prime` | A direct exact case, an empty complete cover, or a completely exhausted collision search with a certified order guard establishes primality. |
| `resource_limit` | A declared budget prevented completion; no primality conclusion. |
| `order_search_incomplete` | None of the attempted bases supplied a factor or the required certified search; no primality conclusion. |
| `parameter_not_coprime` | The chosen modulus is unsuitable because `N` divides `m`; a choice such as `m=1` avoids this case. |

## Complete coverage and exact source-window narrowing

The generator uses the geometric source grid

\[
s_0=1,\qquad s_{j+1}=s_j+\lceil s_j/m_0\rceil,
\]

and the unit residues modulo `m`. Exact two-dimensional Gauss reduction supplies each row and a checkable lattice certificate. For `K = m m0`, the common integer index window has length

\[
J=2\lambda+1,\qquad
\lambda=\left\lceil\frac{4\sqrt N}{K^{3/2}}\right\rceil.
\]

The rows cover every possible integer factor `1 < p < sqrt(N)` when `gcd(N,m)=1`. Empty cells are removed only after checking the public interval and congruence conditions. Axis rows with coefficient `a=0` remain valid and have their own exact recovery branch.

For a row with weighted sum `f(x)=aN/x+bx`, `source_window` bounds the image of its first and last eligible source integers. It also checks the interior critical point `x²=aN/b` when `ab>0`. Comparisons, signed ceilings, floors, and square roots use exact integer arithmetic. The resulting half-open index interval contains every true row witness. It is a certified containing interval from continuous extrema, not a claim that every retained integer is the image of an eligible source integer. No factor is used to choose its endpoints. See the [coverage and axis-narrowing proof](../../papers/sieve-barriers/coverage-proofs.tex), the [full signed critical-point narrowing proof](../../papers/sieve-barriers/cover-implementation.tex), and the [solver source](../../code/atlas-maps/hh_cover_solver.py).

The primality conclusion does not require a semiprime promise. A nonsquare composite has a prime divisor `p < sqrt(N)`, with integer cofactor `q=N/p`. Its covered weighted witness satisfies

\[
(aN+b)-(aq+bp)=(p-1)(aq-b),
\]

which gives the required modular collision. Exact recovery verifies a proper split even when `q` is composite. A completely exhausted search with the required order certificate therefore rules out such a composite. Resource caps and unsuccessful base attempts never substitute for that certificate.

## A hierarchy with a declared list-work cap

A group may use the union of its rows' local masks and source intervals. Local unions can admit extra candidates, but retain every true row witness. Keeping the original common index coordinate also keeps the order-guard span at most `J−1`.

For a group `G`, let `L` be the product of its fresh primes, `S_G` the product of the local union-mask sizes, and `W_G` the number of integer positions in the union of its row intervals. If the disjoint interval lengths are `J_{G,r}`, set

\[
\bar d_G=\sum_r\left(
\left\lfloor J_{G,r}/L\right\rfloor S_G
+\min(J_{G,r}\bmod L,S_G)\right),
\qquad e_G=\min(S_G,W_G).
\]

The filtered group has at most `dbar_G` babies. The preparation count `e_G` chooses between constructing the accepted CRT residues and scanning the interval positions; the complete period of size `L` need not be materialized. An unfiltered group has exact baby count `W_G` and preparation count `min(1,W_G)`.

A bottom-up dynamic program chooses a filtered node, an unfiltered node, or its two optimized children. With `D` actual babies, `Dbar` their summed bound, and `E` the preparation bound, the available unfiltered root proves

\[
D\le\bar D\le J,\qquad E\le\bar D,\qquad
\boxed{\bar D+E\le J+1}.
\]

This is an optimum for the **declared baby-plus-preparation objective over cuts of the fixed hierarchy**. It is not an optimum over all partitions or a wall-time guarantee. Mask compilation, planning, interval merging, sorting, arithmetic bit lengths, polynomial products, and memory are separately charged. The planner computes its certificate without enumerating the candidates. Counts become exact when the relevant interval components comprise whole mask periods. The [complete proof](../../papers/sieve-barriers/union-partitions.tex) also bounds whole-modulus false-match handling under the order guard; [250 finite cases](partition-verification.json) compare the implementation with exhaustive legal-cut costs and brute-force supports.

## The actual-row representation theorem

Assume `K = m m0 = N^{κ+o(1)}` with `0 < κ < 1/3`, and a fresh modulus `L ≤ N^A` for fixed `A`, with the stated coprimality conditions. The specified representation constructs a cell record for every nonempty HH source cell in `N^{1/3} < x < sqrt(N)` and complete explicit baby lists retaining its exact local candidates after source narrowing. Sharing, coordinate translations, row partitions, and sound mask unions are permitted.

There are at least `N^{κ−o(1)}` required cell records. A source band forced onto the axis `a=0` retains at least `N^{1/2−3κ/2−o(1)}` distinct indices, even after the local sieve. Consequently complete representation construction requires at least

\[
N^{\max\{\kappa,\,1/2-3\kappa/2\}-o(1)}
\ge N^{1/5-o(1)}
\]

record operations. This is an output-size argument on actual covering rows, not an inference from balancing an algorithmic upper bound. The [proof](../../papers/sieve-barriers/actual-row-barrier.tex) states the model and extends the axis argument to prime-power local tests.

The theorem does not cover early factor-finding exits, a different treatment of the axis region, compressed or deduplicated row generation, or an implicit collision representation. It supplies no lower bound for unrestricted factoring and no new factoring exponent. Actual centered-mask occupancy has an `O(K)` upper bound in the same proof; the theorem does not assume that the real covering rows occupy every abstract mask class.

## Final verification records

| Report | Declared finite check | Recorded elapsed time |
|---|---|---:|
| [coverage-verification.json](coverage-verification.json) | 3,888 complete covers; 1,128 pruned covers; 64,167 lattice certificates; 6,239 factor witnesses, including 3,944 composite-cofactor witnesses | 1.521621 s for the independent finite checks |
| [actual-row-verification.json](actual-row-verification.json) | 9,677 rows and product/primitivity identities; 5,941 axis rows; 37 forced cells; 337 unit-progression counts | 0.206496 s |
| [partition-verification.json](partition-verification.json) | 250 abstract cases; 14,763 emitted babies checked against brute force and exhaustive legal-cut objectives | 1.299692 s |
| [solver-review.json](solver-review.json) | Every N from 2 through 500: 95 prime results, 404 factor results, no unresolved default cases; 36 special status cases; 7,560 synthetic signed rows | 0.160542 s |
| [solver-verification.json](solver-verification.json) | 1,200 signed-extremum cases; 906 independent integer points; 8 resource/order cases; 28 measured configurations | 3.774315 s for the whole checker |

All five reports passed. The independent solver review uses `primes=()` for its 499-input oracle comparison so that prime-flag trial checks do not bypass the collision engine. Its signed tests cover negative coefficients, critical-point rounding, and an empty source cell. The checks accompany the proofs; enumeration is not their substitute.

The coverage report also contains 92-, 188-, and 512-bit **arithmetic-only** controls. These check row generation and known witness arithmetic, without enumerating their baby windows. They are not large-integer factor-discovery benchmarks.

## Controlled solver measurements

These are **28 cases: seven inputs × four public configurations**. Each entry is one untraced timed solver call. Factors are used only to construct or verify synthetic inputs; every solver call receives `N` and public options. There is no repetition-based uncertainty estimate and no empirical exponent fit. Timings include the solver's measured total, with build, setup, collision, and verification details in [solver-verification.json](solver-verification.json).

- **Full shared:** `partition="unfiltered", narrow=False, m=1`.
- **Narrow shared:** `partition="unfiltered", narrow=True, m=1`; the default.
- **Narrow hierarchy:** `partition="hierarchy", narrow=True, m=1`.
- **Narrow shared, m=30:** `partition="unfiltered", narrow=True, m=30`; the same modulus choice for the entire cohort.

Total elapsed time in **milliseconds**:

| N (bits) | Full shared | Narrow shared | Narrow hierarchy | Narrow shared, m = 30 |
|---|---:|---:|---:|---:|
| 47,897 (16) | 0.907 | 0.937 | 2.102 | 1.192 |
| 100,160,063 (27) | 5.530 | 5.238 | 17.195 | 4.609 |
| 1,030,301 (20) · 101³ | 1.543 | 3.799 | 13.618 | 1.367 |
| 1,000,000,007 (30) · prime | 41.806 | 19.975 | 39.122 | 7.395 |
| 3,312,127,099 (32) | 51.632 | 31.446 | 40.429 | 12.871 |
| 741,270,151,339 (40) | 240.962 | 124.901 | 172.255 | 11.694 |
| 175,160,479,300,297 (48) | 1,169.833 | 545.443 | 739.860 | 37.188 |

Actual baby entries constructed:

| N | Full shared | Narrow shared | Narrow hierarchy | Narrow shared, m = 30 |
|---|---:|---:|---:|---:|
| 47,897 | 67 | 12 | 12 | 2 |
| 100,160,063 | 319 | 86 | 86 | 27 |
| 1,030,301 | 0 | 31 | 31 | 0 |
| 1,000,000,007 | 497 | 134 | 134 | 56 |
| 3,312,127,099 | 633 | 179 | 179 | 118 |
| 741,270,151,339 | 1,889 | 550 | 550 | 469 |
| 175,160,479,300,297 | 5,647 | 1,705 | 1,705 | 1,538 |

The two zero entries for `101³` are early factors found during the order-guard stage; they are not empty planned lists. In all seven hierarchy calls the chosen partition was one unfiltered group, with the same baby count as narrow shared. This cohort demonstrates source-window narrowing and the effect of a declared modulus choice; it does not demonstrate a filtered hierarchy speedup. Small cases can be dominated by setup or find factors sooner with a larger guard.

For the 48-bit input, narrowing changes the common `m=1` window from 5,647 babies to a union of 1,705 positions, and reduces the guard bound from 5,646 to 1,704. Both calls construct 7,357 rows. The `m=30` configuration constructs 2,113 rows and 1,538 babies. These are finite observed work counts, not fitted asymptotic exponents.

### Separate memory pass

The following calls use `N=100160063` and allocation tracing. Their timings are not used above. Counts are Python traced allocation bytes; they exclude interpreter and native allocations that tracing does not observe.

| Configuration | Retained traced bytes | Peak traced bytes |
|---|---:|---:|
| Full shared | 10,088 | 242,866 |
| Narrow shared | 7,996 | 229,826 |
| Narrow hierarchy | 154,212 | 668,852 |
| Narrow shared, m = 30 | 11,204 | 173,716 |

The reusable `(3,5,7,11)` flag payload is **26 bytes**; this excludes row masks, Python objects, and temporary collision data. The full solver checker recorded **40,088 KiB process peak RSS**, which is a different measurement from each traced call. The records charge build, setup, online work, verification, reusable storage, and peak working storage separately. For reuse across `Q` distinct inputs, only reusable build cost is amortized as `T_build/Q`; per-input setup and search remain charged.

Recorded platform: **Intel Xeon Platinum 8573C, Python 3.12.14, Linux 6.18.57, x86_64, glibc 2.41**. The retained JSON files include exact values and source hashes.

## Reproduce the records

Run from the repository root with Python 3.12 or a compatible Python 3 interpreter. These scripts use the checked-in sibling modules and the Python standard library. Each command writes its corresponding report; elapsed times and memory values naturally depend on the environment.

```sh
python problems/rsa/code/atlas-maps/check_hh_coverage.py \
  --atlas problems/rsa/code/atlas-maps \
  --output problems/rsa/artifacts/hh-cover/coverage-verification.json
python problems/rsa/code/atlas-maps/check_hh_actual_rows.py \
  --output problems/rsa/artifacts/hh-cover/actual-row-verification.json
python problems/rsa/code/atlas-maps/check_hh_partition.py \
  --output problems/rsa/artifacts/hh-cover/partition-verification.json
python problems/rsa/code/atlas-maps/check_hh_cover_review.py \
  --output problems/rsa/artifacts/hh-cover/solver-review.json
python problems/rsa/code/atlas-maps/check_hh_cover.py \
  --output problems/rsa/artifacts/hh-cover/solver-verification.json
```

### Reproduce the integration check against pinned main

The [integration checker](../../code/atlas-maps/check_hh_cover_integration.py) compares the installed entry point with main commit `cb98c05c5e4a1205a50675215f815191ff338fbf`, retaining common ancestor `0898d739b88e1b24ea79ff47da311d4887a6a4e1` as an exact input. From a repository checkout containing both commits, prepare the four baseline files and run:

```sh
mkdir -p tmp/hh-cover
git show cb98c05c5e4a1205a50675215f815191ff338fbf:problems/rsa/code/atlas-maps/geniustree.py > tmp/hh-cover/main-geniustree.py
git show 0898d739b88e1b24ea79ff47da311d4887a6a4e1:problems/rsa/code/atlas-maps/geniustree.py > tmp/hh-cover/base-geniustree.py
git show cb98c05c5e4a1205a50675215f815191ff338fbf:problems/rsa/code/atlas-maps/README.md > tmp/hh-cover/main-README.md
git show 0898d739b88e1b24ea79ff47da311d4887a6a4e1:problems/rsa/code/atlas-maps/README.md > tmp/hh-cover/base-README.md
python problems/rsa/code/atlas-maps/check_hh_cover_integration.py \
  --baseline-dir tmp/hh-cover \
  --output problems/rsa/artifacts/hh-cover/integration.json
```

Every API and CLI call runs in a fresh process against the current sibling production modules. Three API cases require `factor_only=True` to reject each of `hh_window`, `hh_batch`, and `hh_cover` with its exact `ValueError`; a fourth case checks `--factor-only --hh-cover` at the CLI, preventing the direct-core early return from silently discarding requested HH work. The [integration record](integration.json) retains exact source hashes, every excluded runtime-measurement path, raw differences, and semantic comparisons; counters, cache flags, budgets, and field presence remain compared. Worker and CLI raw files use a temporary directory that is removed after the check. Omit `--output` to receive the complete JSON on stdout. This is an integration regression check, separate from the factoring measurements above.

Implementation: [coverage generator](../../code/atlas-maps/hh_coverage.py), [N-only solver](../../code/atlas-maps/hh_cover_solver.py), [hierarchy planner](../../code/atlas-maps/hh_partition.py), [collision engine](../../code/atlas-maps/hh_collision.py), and [API documentation](../../code/atlas-maps/README.md).

Checkers: [coverage](../../code/atlas-maps/check_hh_coverage.py), [actual rows](../../code/atlas-maps/check_hh_actual_rows.py), [partition](../../code/atlas-maps/check_hh_partition.py), [independent solver review](../../code/atlas-maps/check_hh_cover_review.py), and [solver measurements](../../code/atlas-maps/check_hh_cover.py).

The covering lattice construction is based on [Harvey–Hittmeir, arXiv:2105.11105](https://arxiv.org/abs/2105.11105). The [paper](../../papers/sieve-barriers/) gives the mathematical attribution and separates classical identities, published algorithms, implementation choices, and the stated representation arguments. Earlier supplied-row experiments remain available in [hh-batch](../hh-batch/).
