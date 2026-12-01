# Residue lifts: exact constraints and candidate extraction

This executable companion separates three operations:

1. Obtain the complete set of local sum residues from a public product.
2. Report every compatible integer in a declared inclusive interval.
3. Test reported integers with an exact discriminant and product check.

The methods accept `N`, public moduli, and public endpoints. No factor labels
enter their preparation or query functions. A modular survivor alone is never
reported as a factorization. The large-input benchmark measures complete local
reporting in fixed windows; it does **not** claim to cover the full sum interval
of a 1024-bit or 2048-bit RSA key.

## Prior art and the contribution of this companion

The two-list CRT range-reporting method follows the modular-hyperbola/subset-sum
approach of Markus Hittmeir, *Integer factorization as subset-sum problem*,
[arXiv:2205.10074](https://arxiv.org/abs/2205.10074), especially Algorithm 6.1 and
Proposition 6.2 in version 2. It is not presented as a new factoring algorithm.
The existing repository's `sum-residues` paper and `atlas-maps/residues.py`
already implement tiled small-prime sum tests. This follow-up provides one
general exact interface for prime-power components, complete arbitrary interval
reporting, a streaming ordered CRT variant, and a reproducible comparison that
charges setup, query, verification, and memory separately.

## API

```python
from engine import SharedIndex, Scalar, Segmented, SplitCRT, factor_in_interval

shared = SharedIndex.build((4, 27, 25, 49, 11, 13))
rows = shared.prepare(10403)
reporter = SplitCRT.prepare(rows)
assert list(reporter.candidates(204, 216)) == [204]

answer = factor_in_interval(10403, 204, 216, shared, "split_crt")
assert answer["factors"] == [103, 101]
```

`SharedIndex.build` requires pairwise-coprime moduli at least two.
`SharedIndex.prepare` requires positive `N` coprime to their product. On an odd
component `m`, it selects precisely those residues `s` for which `s*s-4*N` is a
square modulo `m`. This is valid for odd composite moduli as well as primes.
On even components it uses the exact unit parametrization `a + N/a`; a square
discriminant modulo an even modulus alone is insufficient.

All three reporters implement `candidates(low, high)` in increasing order,
without duplicates, for `0 <= low <= high`. They support singleton intervals,
intervals crossing a period boundary, and intervals longer than a period.
`SplitCRT.candidates_unordered` additionally exposes the output-sensitive
unordered version. An empty half of the CRT partition is allowed.

`factor_in_interval` first tries the public gcd with the index period. It then
performs exact square, parity, and product tests. It returns `factored` only
with proper verified factors, or `unknown` with an explicit reason. Its optional
budget counts the **emitted candidates tested**, not all work. Setup, local
traversal, and reporting still require their separately charged costs. A budget
stop is not a proof of failure; exhausting a supplied interval establishes only
that no proper factorization was found in that interval. A caller must justify
that an interval contains the true sum before claiming complete recovery.

## Correctness of local rows

For an odd modulus `m` and a unit product `r`, a pair of units with sum `s` gives
the square discriminant `(u-v)^2 = s^2-4r`. Conversely, if `d^2=s^2-4r`, then
`u=(s+d)/2` and `v=(s-d)/2` exist because two is invertible modulo `m`. Their
product is `r`, so both are units. For an even modulus the enumeration directly
uses all units `u` and the unique `v=r/u`. Thus the stored row is exact.

The scalar reporter tests the complete local predicates. The segmented reporter
repeats each row's indicator bits with its component period. After shifting by
`low mod m`, bit `j` means that `low+j` satisfies that component. Their bitwise
intersection therefore represents exactly the conjunction. Consecutive blocks
partition the requested interval, and extraction of low set bits preserves order.

## Split-CRT correctness and costs

Partition the moduli into coprime products `a` and `b`, and materialize only the
two half-residue sets `X` and `Y`. Put `M=a*b`, `A=|X|`, and `B=|Y|`; the
implementation swaps halves so `A<=B`. For each half residue form

```text
alpha(x) = x*b*(b^-1 mod a) mod M
beta(y)  = y*a*(a^-1 mod b) mod M.
```

The CRT representative is `(alpha+beta) mod M`. Each pair gives one distinct
full residue. For a target segment `[l,u]` within `[0,M-1]`, a fixed `alpha`
contributes precisely the sorted `beta` values in the two intervals

```text
[l-alpha,   u-alpha]
[l+M-alpha, u+M-alpha].
```

The intervals account for the two possible carries, since `0<=alpha+beta<2M`.
Binary searches locate each range without forming the `A*B` Cartesian product.
For unordered output the query requires `O(A log(B+1)+K)` comparisons and
reported entries for one period piece, where `K` is the number of hits. The
ordered version merges at most `2A` increasing streams with a heap, giving
`O(A log(B+1)+K log(A+1))`. Heap keys are local residues, avoiding repeated
comparisons of the common large absolute offset.

If the input interval meets `J` periods, processing those pieces sequentially
gives `O(J A log(B+1)+K log(A+1))` ordered query operations and `O(A)` live heap
entries, in addition to the stored halves and returned output. When the interval
has fewer than `M` integers, `J<=2`. Every output additionally needs an addition
to its absolute interval offset, whose bit length is charged.

The half construction costs `O(k(A+B))` CRT combinations under a conservative
bound, where `k` is the number of components: each intermediate half cardinality
is at most its final cardinality. Sorting adds `O(B log(B+1))` comparisons.
Thus the smaller index can contain `A+B` entries even when a full index would
contain `A*B`. This can reduce materialization and query work, but `A` and `B`
themselves can grow exponentially with the number of components. No polynomial
bound in the bit length of `N` is asserted.

### Six-component cost record

Let `W=high-low+1`, `B0` be the segmented block width, `D=ceil((B0+max(m))/w)`,
`k` the number of moduli, `H=sum(m)`, and `h` the maximum bit length of `N`,
the endpoints, and `M`. The measured periods and component squares fit a 64-bit
word, while a 2048-bit input does not. All large-input reductions and emitted
absolute values still cost `O(ceil(h/w))` word work. The table describes the
actual reporting implementations up to allocation and interpreter constants.

| Component | Accounting |
| --- | --- |
| `T_build` | Shared square flags and even-component inverse lists. `O(H)` small-word square work, plus explicit inverse construction; the latter is `O(H log(max(m)))` small-word work conservatively. |
| `T_setup` | Public reductions/gcd, selected complete rows, then method-specific preparation. Local row construction costs `O(H+k ceil(h/w))` small-word work after the shared data. Split-CRT adds half construction and sorting. Segmentation adds `O(kD+H)` small-word work for the measured one-word row periods. |
| `T_online` | Scalar visits the sparsest local wheel and tests the remaining rows; segmentation uses `O(ceil(W/B0) k(D+ceil(h/w)) + K(D+ceil(h/w)))` word work with Python integer bit extraction; split-CRT uses the range-reporting bounds above, plus `O(K ceil(h/w))` output arithmetic. |
| `T_verify` | All `K` exact discriminant/square/parity/product tests, `K V(h)` with polynomial `V`; `O(K h^3)` is a conservative schoolbook bit bound. Benchmarks test every output rather than stop on the first factor. |
| `S_index` | Shared data plus the retained prepared object. Split-CRT stores `A+B` residues and the local rows; segmentation stores `k` long masks. JSON records actual deduplicated CPython object sizes as well as raw shared payload. |
| `S_peak` | Separate `tracemalloc` samples include fresh construction, preparation, and the complete output list. Whole-process RSS is also recorded and has a broader scope. |

For general periods exceeding a word, the CRT arithmetic and comparisons have
their respective `O(log M)`-bit operand costs, and stored half entries require
`O(log M)` bits each. The arithmetic-operation counts above must not be read as
unit-cost big-integer bounds. A conservative conversion charges `O(h^2)` bit
work to each arithmetic operation and `O(h)` to each comparison or emitted
integer. Materialized local rows also cost at least their explicit output size.

## Reproduce the audit and measurements

From the repository root:

```sh
python3 problems/rsa/code/residue-lifts/benchmark.py
```

The script defaults to three timing rounds, rotates method order, and pins its
process to the first CPU in its existing allowed affinity when supported. It
records Python, operating system, CPU model, affinity, source hashes, random
seed, complete public inputs, result counts, result hashes, and raw phase times.
No third-party Python packages are required.

Optional commands separate independent phases:

```sh
python3 problems/rsa/code/residue-lifts/benchmark.py --checks-only
python3 problems/rsa/code/residue-lifts/benchmark.py --base prime
python3 problems/rsa/code/residue-lifts/benchmark.py --base powers
python3 problems/rsa/code/residue-lifts/benchmark.py --base wider_prime
python3 problems/rsa/code/residue-lifts/benchmark.py --combine
```

Outputs go to `problems/rsa/artifacts/residue-lifts/` unless `--output` selects a
different directory. The finite audit verifies local rows against direct unit
enumeration, compares complete sorted results across all reporters and a scalar
predicate reference, exercises empty halves and multiple periods, and recovers
64 freshly generated exact small semiprimes. It also checks budget exhaustion
and intervals that exclude the unique semiprime sum.

The timing cohort consists of five deterministic coprime odd integers of 32,
128, 512, 1024, and 2048 bits. No primality or semiprime claim is made for those
kernel inputs. Window starts are computed publicly as `ceil(2*sqrt(N))` plus a
small function of `N`, and window widths are 4,096, 65,536, and 1,048,576 integer
positions. For each input and width, all methods emit the identical complete
sorted list. Its construction, including heap ordering and output allocation,
is timed in `T_online`; exact integer verification is timed separately.

The bases are `(4,3,5,7,11,13)`, `(4,27,25,49,11,13)`, and
`(4,3,5,7,11,13,17,19,23)`. Different bases impose different constraints, so a
runtime comparison across bases must also report their survivor counts. A lower
count from a prime-power base does not imply that every input benefits from
lifting; the theorem companion treats the nonsingular and singular cases.

One setup is reused for the three nested windows of each input. The amortized
ledger charges one shared build, five distinct per-input setups, and all fifteen
window queries and verifications. Thus its denominator is explicitly `Q=5`
distinct inputs, not an inflated count of repeated calls. Query medians, cold
first-query costs, and the individual timings are retained separately.

Timing values are observations on a shared host, not asymptotic evidence or a
forecast for full RSA factorization. The exact candidate equality and witness
checks support implementation correctness on the tested range; the mathematical
arguments above establish the general reporting guarantees.

## Adaptive preparation: remove redundant lifts exactly

`adaptive_benchmark.py` adds `AdaptiveIndex`, a wrapper that reduces the period
before selecting local rows and building the two CRT halves. It preserves the
accepted set of **all integers**, not just the outputs observed in a test window.

For a declared odd prime power `p**E`, if `N` is a quadratic nonresidue modulo
`p`, replace that component by `p`. Every accepted base sum has a nonzero square
discriminant: a zero discriminant would make `N` a square modulo `p`. A nonzero
square has a square root at every higher prime-power precision, so every lift
of that sum class remains accepted. A rejected base class can never become
accepted. Raising the exponent therefore imposes exactly the same predicate.

For the binary component, apply the proved stabilization rules:

- If `N mod 8` is 3 or 7 and `E>=3`, replace `2**E` by 8.
- If `N mod 8` is 5 and `E>=5`, replace `2**E` by 32.
- Otherwise retain the declared exponent.

These rules follow by writing `N=a*a-d*d` with `a=(p+q)/2`. In the first case
`a` is even and `d` is odd, and the odd-square criterion is decided modulo 8.
In the second case `a` is odd and `d` has 2-adic valuation one; the criterion is
`a*a-N == 4 (mod 32)`, which depends only on `p+q mod 32`. The theorem companion
gives the complete local classification, including the branches retained here.

```python
from adaptive_benchmark import AdaptiveIndex

shared = AdaptiveIndex.build(((2, 10), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)))
prepared = shared.prepare(10403)
assert list(prepared.candidates(204, 216)) == [204]
```

The wrapper builds the full fallback tables and the possible reduced tables in
the shared phase. All of that time and retained memory is charged. This design
supports arbitrary future inputs without silently assuming their character
values. The per-product setup computes the public characters, chooses the
proved-equivalent components, and builds only the selected CRT halves. It is a
materialized small-base engine; the separate cylinder implementation is the
route for exponents too large to enumerate.

Run the complete adaptive audit and three-round benchmark with:

```sh
python3 problems/rsa/code/residue-lifts/adaptive_benchmark.py
```

It writes `adaptive_checks.json`, `adaptive_results.json`, and
`adaptive_summary.csv`. The baseline and adaptive algorithms emit identical
complete ordered lists in every timed window. Both public challenge integers
are read from existing repository records with their input hashes and source
URLs, alongside the five coprime odd kernel inputs. No factor labels are used.

For the public RSA-2048 integer, the declared components
`(1024,27,25,49,11,13)` reduce to `(32,3,5,7,11,13)`. The period decreases from
4,843,238,400 to 480,480 and the two half sizes from `1260+2880` to `15+24`,
without losing or gaining one accepted integer. On the measured 4,096-position
window, both report two candidates. The three-round median setup falls from
1,512.61 to 76.44 microseconds, and ordered reporting from 1,130.16 to 20.09
microseconds. Including cold construction and both exact verification tests,
the corresponding median totals are 3,045.75 and 507.77 microseconds.

The RSA-280 integer has positive quadratic character at 3, 5, and 7, so none
of those odd lifts is removed. Its binary component still reduces from 1024
to 32 because this input is 5 modulo 8. The odd-only profile explicitly records
the case where adaptive selection has no reduction to exploit and adds setup
overhead. Exact verification costs can dominate long windows, and small timing
differences between mathematically identical verification loops are host noise.

The finite audit checks 2,189 unit-product components, including 1,328 reduced
cases, over 1,145,852 complete residue positions and 144 complete intervals.
All 252 timed ordered-output comparisons pass. No challenge factor is found;
the displayed improvements concern the exact same declared local predicates
and finite windows, not complete RSA recovery.

## Compressed progressions: counting and ranked selection

`compressed.py` represents a compatible local row by disjoint pairs
`(residue, modulus)`. Each pair denotes every integer in that arithmetic
progression; its modulus divides the requested prime power. Stable branches
are retained at the precision where their square status is decided, while
only singular branches require further lifting. The complete expanded row is
never needed. Odd-prime rows use `O(p*E)` classes and binary rows use `O(E)`.

The public API includes `odd_prime_power_cylinders`, `two_power_cylinders`,
`combine_cylinders`, `density`, `count_interval`, `select`, and `iterate`.
Counts use inclusive integer endpoints and permit negative endpoints; an empty
interval counts as zero. `select` uses a one-based rank and rejects a rank
outside the surviving interval. Both counting and selection require a disjoint
family; the provided construction and CRT composition preserve disjointness.

```python
from compressed import (
    odd_prime_power_cylinders, two_power_cylinders,
    combine_cylinders, count_interval, select, iterate,
)

N = 10403
classes = combine_cylinders([
    two_power_cylinders(N, 32),
    odd_prime_power_cylinders(N, 3, 16),
    odd_prime_power_cylinders(N, 5, 8),
])
assert count_interval(classes, 204, 216) == 1
assert select(classes, 204, 216, 1) == 204
assert list(iterate(classes, 204, 216)) == [204]
```

Direct construction has no shared table: its work belongs to `T_setup`.
For `K` disjoint classes, counting uses `K` exact floor-difference evaluations.
Selection performs prefix counts by binary search, and ordered iteration merges
the progressions with a heap. Combining several component families can still
produce the product of their class counts, and all large-integer arithmetic
and stored moduli retain their bit costs. A selected modular rank is not the
rank of the actual hidden factor sum.

Reproduce the complete local audit and the public-challenge count/select study:

```sh
python3 problems/rsa/code/residue-lifts/verify_theorems.py
python3 problems/rsa/code/residue-lifts/verify_theorems.py --benchmark --cpu 1
```

The optional CPU must belong to the process's allowed affinity; omit `--cpu`
when pinning is not wanted. The commands write `theorem_checks.json` and
`compressed_benchmark.json` in the companion artifacts directory. They compare
expanded small rows against direct unit enumeration and independently verify
selected ranks and prime-power square conditions. Challenge experiments use
the safe interval from `ceil(sqrt(4*N))` through `floor(N/3)+3`, under the
distinct-odd-prime promise, without a balance assumption.

## Rounded hints: supplied measurements and exact decoding

`rounded_hints.py` decodes a supplied integer estimate of

```text
floor((alpha*p**degree + beta*q**degree)**(1/degree)),  p > q >= 1,
```

with a certified integer error bound. Its positive family requires
`alpha > beta >= 0`; its negative family requires `alpha >= abs(beta)` with
`beta < 0`. The degree and `alpha` are positive integers. Comparisons and
inverse endpoints use integer powers and integer roots, without floating-point
rounding. The module does not calculate a hidden hint from `N` alone.

`rounded_hint_interval` returns inclusive bounds containing every compatible
larger-factor integer; `low > high` denotes an empty interval.
`rounded_hint_interval_bisect` is an independent exact reference.
`candidate_bound` gives the proved bound, optionally incorporating a certified
residue stride. `recover_unique_pair` is restricted to families meeting the
one-candidate criterion and returns only a verified integer pair; it does not
assert primality. Its `odd_only` option uses the certified parity of odd factors.

```python
from rounded_hints import (
    recover_unique_pair, rounded_hint_interval, candidate_bound,
)

# For this example the supplied value is floor(sqrt(103**2 - 101**2)) = 20.
assert recover_unique_pair(10403, 20) == (103, 101)

# An uncertain measurement comes with the explicit promise of error <= 2.
low, high = rounded_hint_interval(10403, 20, error=2)
assert low <= 103 <= high
assert high - low + 1 <= candidate_bound(error=2)
```

Run the exact and uncertain-hint audit with an explicit artifact destination:

```sh
python3 problems/rsa/code/residue-lifts/verify_rounded_hints.py --output problems/rsa/artifacts/residue-lifts/rounded-verification.json
```

The audit compares the closed-form integer endpoints with independent bisection
on 66,048 exact and 16,224 uncertain intervals. Known factors produce the supplied
hints only in the outer verifier. Its large controls are integer-factor pairs
without a primality claim.

The conditional small-root recovery the paper describes is now implemented in
`lattice_recovery.py`. It supplies the lattice stage the manuscript left open:
given `N` and a reading that pins the larger factor `p` to within about
`N**(1/4)` (an interval, or a rounded hint plus a certified error), a
Coppersmith / Howgrave-Graham lattice recovers `p` exactly — even when the
interval still contains exponentially many integers. It includes an exact
rational LLL, the Howgrave-Graham construction for the divisor `p >= N**(1/2)`,
and `recover_from_rounded_hint`, which routes the decoder's certified interval
into the lattice when its width is within the bound.

```python
from lattice_recovery import recover_factor_near, recover_from_rounded_hint

# known-high-bits form: p0 agrees with p except the low s bits, X = 2**s < N**(1/4)
p = recover_factor_near(N, p0, X)                 # returns a factor, or None

# rounded-hint form: a supplied estimate with certified absolute error
result = recover_from_rounded_hint(N, estimate, error, alpha=1, beta=-1, degree=2)
```

`lattice_on_challenges.py` runs this stage against a challenge file using the
only anchor derivable from `N` alone, `p0 = floor(sqrt(N))`. It recovers `p`
exactly when `|p - sqrt(N)| ~ (p-q)/2 <= N**(1/4)`, i.e. when the factors are
very close. Measured: **0 of 29** public RSA challenges (RSA-280 … RSA-2048,
all balanced, gap `~ sqrt(N) >> N**(1/4)`), and **12 of 38** atlas challenges —
precisely the very-close pairs (every consecutive-prime semiprime through
257 bits, plus the even/perfect-power cases), and none with a real factor gap.
The per-target tables are in `../../artifacts/residue-lifts/lattice-on-*.json`.
This is the same set Fermat reaches in one step; the lattice adds no factoring
power, it validates the stage end-to-end on real entries and marks the wall.

The scope is unchanged and stated plainly: the lattice **consumes** a reading, it
does not obtain one from `N`. A hint such as `floor(sqrt(p*p - q*q))` is a
function of the secret factors, and producing it from `N` is equivalent to
factoring; `hint_feasibility(N)` states the accuracy threshold and why `N` alone
cannot meet it for a balanced modulus. Run
`python3 problems/rsa/code/residue-lifts/verify_lattice_recovery.py` to check LLL
reduction, recovery across sizes, exact-hint agreement, and graceful failure on
coarse readings.

To regenerate the paper figures and tables after the records are available,
run `python3 problems/rsa/code/residue-lifts/make_figures.py`. That optional
presentation step uses NumPy and Matplotlib; the arithmetic companions use
only the Python standard library.
