# Exact candidate location for Sawtooth Hilo

This C/GMP component locates and completely checks possible divisors in a
declared interval. A separate planner starts with a scalar-candidate budget
and computes the exact source region it covers.

[Complete paper](../../papers/candidate-location/) ·
[PDF](../../papers/candidate-location/paper.pdf) ·
[Correctness evidence](../../artifacts/candidate-location/)

The completed mathematical results are a sharp intermediate congruence lift,
an exact arithmetic-progression range bound, quadratic recovery, inverse
budget planning, and a geometric weight-minimization theorem. The code uses
only public inputs. It does not assume a hidden factor residue.

## Build and check

GMP development headers, a C11 compiler, and Make are required.

~~~sh
make
make check
~~~

For the retained strict compilation:

~~~sh
make clean
make CFLAGS='-O2 -std=c11 -Wall -Wextra -Wpedantic -Werror' all check
~~~

The check target runs three C programs. It checks exact arithmetic, complete
coverage, and interrupted-search behavior. Performance benchmarking is
deferred; no wall-time comparison or speedup is inferred from these checks.

## Commands

~~~text
candidate_location plan N L U M RESIDUE A B
candidate_location window N L U [options]
candidate_location hilo N R [options]
budget_window N a b m r K
~~~

Search options are `--modulus M --weights W --plan-steps P --candidates K`.
Defaults are `M=60, W=8, P=100000, K=10000`.
All source endpoints are inclusive.

| Command | Meaning |
| --- | --- |
| `plan` | Compute one branch's exact source bounds, lift, and scalar candidate progression. It does not decode that progression. |
| `window` | Cover every unit residue branch in the supplied interval and decode all selected targets, subject to the shared work caps. |
| `hilo` | Compare the larger prime with `R`, under the explicit promise that `N=p*q` for distinct odd primes `p>q`. |
| `budget_window` | Compute a strict sublevel interval covered by at most `K` scalar targets for the supplied weight/residue branch. |

The main search supports `1<=M<=65536` and `1<=W<=64`. The source
interval must satisfy `N>=2` and `2<=L<=U<N`. The single-branch planner
requires `0<=RESIDUE<M`, a unit residue, and `gcd(N,M)=1`.
Modulus one uses the sole residue zero.

`budget_window` independently supports arbitrary-precision positive
`a,b,m` and arbitrary-precision `K>=0`. It normalizes signed residues.
Its interval contains positive source integers and is **not** automatically
intersected with `[2,N-1]` or the larger-factor domain. Intersect it with
the desired public domain before using it in a complete search.

## The exact coordinate

For a possible divisor `x`, put

\[
F_{a,b}(x)=aN/x+bx.
\]

On the public branch \(x\equiv r\pmod m\), define

\[
g=\gcd(br^2-aN,m),\qquad D=mg,\qquad
\tau=(br+aNr^{-1})\bmod D.
\]

Use \(\tau=0\) when \(D=1\). Every actual divisor in the branch makes
\(F_{a,b}(x)\) an integer congruent to \(\tau\pmod D\).
This is the exact projection of the local product solutions modulo \(m^2\):
there are exactly \(m/g\) image residues modulo \(m^2\), forming that class.
Local modular sufficiency does not imply an integer factorization.

Full stationarity is the case \(g=m\), giving \(D=m^2\). Intermediate
lifts can use smaller coefficients and leave fewer scalar candidates.
The code evaluates the actual target count, including residue alignment.

The eligible source progression has first and last terms

\[
A=L+((r-L)\bmod m),\qquad Z=U-((U-r)\bmod m).
\]

Its maximum weighted value is at an endpoint. Its minimum is at one of
the two eligible neighbors of \(\sqrt{aN/b}\), clamped to the endpoints.
The implementation finds those points with integer square roots and compares
rational values by cross multiplication. It never scans the source AP.

Every integer target in the resulting range and the class \(\tau\bmod D\)
is decoded using

\[
\Delta=u^2-4abN,\qquad x=(u\pm\sqrt{\Delta})/(2b).
\]

The code checks squarehood, integrality, source membership, the residue,
properness, exact division, and multiplication back to \(N\).
With \(a>1\), a root may divide \(aN\) without dividing \(N\); the final
division is essential.

## Exact examples

### A partial lift leaves fewer targets

~~~sh
./candidate_location plan 1022117 900 1010 12 1 1 1
./candidate_location plan 1022117 900 1010 12 1 1 5
./candidate_location plan 1022117 900 1010 12 1 5 1
~~~

The source progression is `901,913,...,1009`.

| Weights \((a,b)\) | \(g\) | \(D\) | \(\tau\) | Exact scalar targets |
| --- | ---: | ---: | ---: | --- |
| \((1,1)\) | 4 | 48 | 6 | 2022 |
| \((1,5)\) | 12 | 144 | 10 | 5770, 5914, 6058 |
| \((5,1)\) | 12 | 144 | 26 | 6074, 6218, 6362, 6506 |

In the primitive box \(1\le a,b\le8\), the last two are the only fully
stationary choices. The partial lift leaves one target instead of three or
four. Its discriminant is \(2022^2-4N=16\), recovering \(1009\cdot1013\).
This is an exact candidate-count comparison, not a runtime measurement.

### The discrete source bound removes a continuous survivor

~~~sh
./candidate_location plan 77 2 5 3 2 1 8
~~~

Here \(D=9,\tau=5\). The continuous integer enclosure \([50,55]\)
contains target \(50\). The source AP contains only \(2,5\), whose
weighted values are \(109/2,277/5\). The integer points in their real
range hull form \([55,55]\), containing no allowed target. That branch
is excluded with zero discriminant candidate tests.

### Start with the budget

~~~sh
./budget_window 143 1 1 8 1 0
./budget_window 143 1 1 8 3 1
./budget_window 77 1 1 1 0 0
~~~

Let

\[
c=\lceil\sqrt{4abN}\rceil,\quad
u_0=\tau+D\lceil(c-\tau)/D\rceil,\quad T=u_0+KD.
\]

Every divisor in the branch satisfying

\[
bx^2-Tx+aN<0
\]

must map to one of the \(K\) targets \(u_0+jD\), \(0\le j<K\).
The planner computes the strict integer endpoints exactly, including square
discriminants.

For `143 1 1 8 1 0`, it returns \([6,26]\) and the eligible values
\(9,17,25\). They are excluded by the zero-target certificate.
For `143 1 1 8 3 1`, the interval is \([4,36]\); the sole target \(24\)
recovers the branch factor \(11\).
For `77 1 1 1 0 0`, the strict interval is \([8,10]\).
The actual factors \(7,11\) are boundary roots and must remain excluded
from that claimed empty region.

Planning a positive-budget window does not establish that its candidates
have been processed. A caller must still decode them.

## What is optimized

For each nonempty source branch, complete window search compares primitive
weights \(1\le a,b\le W\), chooses the smallest exact target count, and
breaks ties lexicographically. The first zero count permits early
completion; a nonzero optimum requires finishing the declared box.

This is a finite-family candidate-count optimum. Coefficient arithmetic,
row construction, modulus selection, and the number of source cells still
cost work. Neither the chosen modulus nor the global scheduling policy
is claimed optimal.

The paper separately proves that, for fixed \(a\), the exact AP image
width is minimized over real positive slopes at \(b_*=aN/(AZ)\).
For a restricted slope set, only the closest admissible slopes on either
side need be checked for **width** minimization. Different slopes can have
different \(D,\tau\), so that theorem does not replace exact target-count
optimization. The current C search uses the latter.

## Statuses, promises, and caps

| Status | Contract |
| --- | --- |
| `factor` | A proper factor pair was verified by exact division and multiplication. Window search makes no primality claim. |
| `empty` in window mode | Every eligible branch completed; no proper divisor lies in the requested interval. |
| `empty` in Hilo mode | A completed side exclusion or domain argument proves the printed direction. It does not say \(N\) is prime. |
| `limit` | Work remains. Any Hilo direction is `UNKNOWN`. |
| `invalid` | A domain, configuration, or counter-safety precondition failed. |

Window search first checks \(\gcd(N,m)\). A proper gcd is returned as
a **global factor witness**, even when it lies outside the interval.
That result alone does not settle whether the interval contains a divisor.
If the gcd equals \(N\), the configuration is invalid.

Hilo assumes, and does not prove, distinct odd semiprimality. It rejects
even numbers, squares, and \(N<15\), but those checks are not a semiprimality
test. Its unconditional larger-factor domain under the promise is
\([\operatorname{isqrt}(N)+1,\lfloor N/3\rfloor]\).
It checks the row exactly and otherwise searches the shorter numerical side.
Complete exclusion below the cut proves `HIGHER`; complete exclusion
above it proves `LOWER`. A local interior hole alone gives no direction.

A factor result can carry `HIGHER` or `LOWER` if found away from the cut.
`FOUND` means the recovered larger factor equals the cut.
Numerical side length is a scheduling policy, not a proved cost optimum.

The shared planning cap charges every residue-label visit and weight-pair
trial, including rejected nonunits and nonprimitive pairs. The separate
shared candidate cap charges every scalar target decoded. Neither resets
between branches. Initial validation, modulus gcd, and Hilo row/domain
checks are outside these two caps; their applicable counts are reported.

The search candidate cap cannot exceed
`9223372036854775806 = UINT64_MAX/2 - 1`.
This keeps counters exact even when both quadratic roots are inspected.
The independent reverse-budget planner has an arbitrary-precision budget.
Neither cap is a wall-time or bit-operation limit.

Large mathematical integers are decimal JSON strings. Named operation
counters are JSON numbers. Exit codes are `0` for completed results,
`1` for incomplete search, and `2` for invalid input.
`next_residue` and `next_sum` are diagnostics, not a persistent restart token.
`last_complete_plan` is one current/final branch plan, not the entire cover.

## C API and integration

See [candidate_location.h](candidate_location.h). Initialize and clear
`cl_plan` and `cl_result` with the corresponding functions. Inputs and
output GMP storage must be distinct. Reusing an initialized result is
supported.

The callable entries are `cl_plan_weight`, `cl_search_window`, and
`cl_hilo`. The budget planner is a separate executable. The existing
classical C factor dispatcher and Python solver do not automatically invoke
this component.

A caller may retain complete empty intervals, accept verified factors,
and give unresolved regions a new declared budget. It must preserve branch
conditions and distinguish partial coverage from a completed side.

## Work accounting and scope

The paper records shared build/index cost, per-input setup, online decoding,
verification, index storage, and peak live storage separately. With \(V\)
visited residue labels, \(H\) tried weight pairs, and \(Q\) decoded targets,
the streamed arithmetic costs are bounded by
\(O((V+H+Q+1)A(B))\), where \(B\) includes all intermediate bit lengths
and \(A(B)\) bounds a constant number of exact big-integer stages.
There is no retained factor-answer table.

Across a global cover, the number of cells or targets can still be
exponential in \(\log N\). These results give complete local mathematics
and finite implementations. They establish neither a new general factoring
exponent nor a factorization of RSA-280 or RSA-2048. No historical novelty
claim or new Lean formalization is made.
