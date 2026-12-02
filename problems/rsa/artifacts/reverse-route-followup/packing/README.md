# Complete finite current-word decoders

Author: Dom the Developer

## Results

The domain consists of every distinct prime pair `p > q`, with `p < 2^n`.
The root is `N=p*q`. Every graph edge changes one bit of a `2n`-bit word.
Different routes have no vertex in common, including roots and terminals.
Explicit functions of the current word advance the routes and fix terminals.

| Operand width | Encoding | Pairs | Hamming sum | Total edges | Maximum edges | Distinct words |
|---:|---|---:|---:|---:|---:|---:|
| 4 | Raw | 15 | 54 | **54, optimal** | 6 | 69 |
| 4 | Separated, c=0 | 15 | 69 | **69, optimal** | 7 | 84 |
| 5 | Separated, c=0 | 55 | 328 | **330, optimal** | 9 | 385 |
| 5 | Separated, c=26 | 55 | 318 | **318, optimal for c=26** | 9 | 373 |
| 5 | Separated, c=30 | 55 | 316 | **316, optimal over all 32 constants** | 9 | 371 |

The raw terminal is `2^n*p+q`. A separated terminal is `2^n*p+code_c(q)`,
where `code_c(2)=c` and `code_c(q)=q-1` for odd primes. The raw four-bit
existence result was already in the published catalog; this directory
provides another witness and a complete Lean certificate. The sentinel-26
and sentinel-30 witnesses are independently checked and formally certified here.

Both four-bit families and the sentinel-26 and sentinel-30 families make every route shortest.
For sentinel 0 at five bits, 54 routes are shortest and `(19,2)` needs two
extra edges. Lean checks all table entries, complete domains, and optima.

## The exact 330-edge obstruction

For `(19,2)`, the root is 38 and the sentinel-0 terminal is 608. Their Hamming
distance is four. All shortest terminal predecessors are occupied:

| Predecessor | Required terminal of another pair |
|---:|---|
| 96 | (3,2) |
| 544 | (17,2) |
| 610 | (19,3) |
| 612 | (19,5) |

Every other one-bit predecessor of 608 is distance five from 38, forcing
at least six edges for this pair. The other pairs retain their Hamming
lower bounds, so the total is at least `328+2=330`. The constructed family
attains this bound. Its only detouring path is
`[38,294,806,870,868,864,608]`, with flips `[8,9,6,1,2,8]`.
Bit 8 provides the detour and is restored at the end.

## Final optimum over all 32 constant sentinels

Sentinel 30 produces 55 shortest, disjoint routes with 316 total edges and
371 visited ten-bit words. Lean checks the Hamming sum for every constant
`c:Fin32`: all constants except 14 have sum at least 316. Constant 14 has
sum 314, but the two required detours proved below force at least 318 edges.
The sentinel-30 family therefore attains the exact aggregate optimum over
**all 32 constants**, keeping the odd-prime code `q-1` and one-bit edges fixed.
This includes odd or otherwise infeasible constants; no feasible-family
classification is needed for the lower bound.

The actual decoder is
`z=next30^9(N); p=z/32; q=(if z%32=30 then 2 else z%32+1)`.
Lean proves recovery of both original primes for every promised input.
Absorbing terminals make extra applications harmless for shorter paths.

The encoding generalizes to `c_n=2^n-2`. For every `n>=2` and
`2<=q<p<2^n`, the inequality `q-1<c_n` prevents any smaller-factor code
collision. Lean proves injectivity, recovery of both factors, the `2n`-bit
bound, and separation of prime terminals from prime-product roots. These
are all-width encoding results; the routing certificate remains finite.
See `TOP_SENTINEL.md` for the final construction and theorem names.

## Earlier six-constant comparison

The complete five-bit class of in-range even constants with nonprime
successor is `{0,8,14,20,24,26}`. Their Hamming sums are respectively
`{328,326,314,328,328,318}`. Lean proves this classification using both
finite trial primality and ordinary divisor primality.

Sentinel 14 forces two detours. For `(17,2)`, root 34 and terminal 558 are
distance three; its shortest terminal predecessors are 554, the terminal
of `(17,11)`; 550, the terminal of `(17,7)`; and 46, the root of `(23,2)`.
For `(19,2)`, root 38 and terminal 622 are distance three; its shortest
terminal predecessors are 614, the terminal of `(19,7)`; 558, the terminal
of `(17,2)`; and 110, the terminal of `(3,2)`. Each route requires at least
five edges, so sentinel 14 has aggregate lower bound `314+4=318`.

All other constants in this six-element class have Hamming lower bound at least 318. Sentinel 26
attains 318, proving the exact optimum over the entire six-constant class
and all complete disjoint one-bit route families for those encodings.
This does not claim an attaining sentinel-14 family has been constructed.

The six-element class is defined by the nonprime-successor condition; it
does not exhaust valid encodings on the ordered-pair domain. Sentinel 30
is valid because 31 cannot be the smaller factor of a pair below 32. The
final 316 result above supersedes this restricted 318 comparison.

## Formal coverage and reproducibility

The six packing modules use Lean 4.35.0. They import the published `RouteGeometry`
and the follow-up `SentinelEncoding`. Every finite certificate uses ordinary
`decide`, checked by the kernel. No solver result is a theorem assumption.

| Module | Coverage |
|---|---|
| `PackingCore.lean` | Width-general checked one-bit steps; semantic traces; conversion to `ReverseRoutes.Path`; last-edge decomposition; disjointness from a duplicate-free concatenation; aggregate Hamming lower bound. |
| `PackingCertificates.lean` | Raw and sentinel-0 families, full prime domains, endpoints, width bounds, genuine walks, disjointness, current-word convergence, absorbing terminals, legal-or-fixed transitions, resource counts, four-bit optima. |
| `FiveBitOptimality.lean` | Sentinel-0 four-predecessor obstruction, six-edge bound for the blocked pair, impossibility of all-shortest packing, exact aggregate optimum 330. |
| `SentinelLowerBounds.lean` | Classification of constants, exact Hamming sums, both sentinel-14 obstructions, lower bound 318 across the six-constant class. |
| `SentinelCertificates.lean` | Complete sentinel-26 table, all shortest routes, ordinary-prime coverage, recovery of both factors, exact six-constant optimum, bridge from trial to ordinary primality. |
| `TopSentinel.lean` | All-width top-sentinel encoding, complete sentinel-30 decoder, actual factor recovery, and exact 316-edge optimum over all 32 constants. |

The central final theorems are
`ReverseRoutePacking.TopSentinel.all_constants_exact_optimum`,
`ReverseRoutePacking.TopSentinel.recover30_both_factors`,
`ReverseRoutePacking.separatedFive_exact_optimum`,
`ReverseRoutePacking.Sentinel.recover26_both_factors`,
`ReverseRoutePacking.Sentinel.six_sentinel_exact_optimum`, and
`ReverseRoutePacking.Sentinel.all_admissible_sentinels_lower_bound`.

`formalization_manifest.json` records the first five modules and their 101
theorems. `TopSentinel.manifest.json` and `TopSentinel.axioms.log` record the
26 additional theorems and their audit: 127 packing theorems in total.
The combined project verifier writes its full receipt to
`../lean-verification.json` and its detailed audit to `../lean-logs/Audit.log`.
The audits permit only the standard Lean axioms `propext`,
`Quot.sound`, and `Classical.choice`; there are no added axioms, unfinished
proofs, or `native_decide` shortcuts.

The shortest-route solver chooses one vertex at each Hamming layer in each
pair's shortest DAG, requires the next selected vertex to be a successor,
and imposes unit capacity on every word across pairs. Other pairs' roots
and terminals are excluded. This finite model is equivalent to the disjoint
shortest-path question. The detour solver uses a time-expanded graph with
two extra steps only for `(19,2)`. Its witness attains the separate Lean
lower bound; no solver claim of optimality is trusted.

The `.smt2.gz` archives preserve the finite constraint systems in compressed
form. Their corresponding JSON files record solver version, result, timing,
the SHA-256 of the uncompressed SMT text, and any witness.
`separated_5.json` records shortest-packing UNSAT, independently established
by the Lean obstruction. `verify_witnesses.py` imports neither Z3 nor the
solver scripts; it independently checks all domains, endpoints, bounds,
edges, lengths, distinct words, and transition tables. It also derives the
six-sentinel lower-bound comparison and obstruction owners.
`verify_top_sentinel.py` separately checks the final code-30 family, both-factor
recovery, all 32 Hamming sums, and the sentinel-14 obstruction.

The commands below assume the working directory is `problems/rsa`.
The verifiers need Python 3; new solver runs also need the `z3-solver` package.

To check the published numerical certificates:

```bash
python code/reverse-route-followup/packing/verify_witnesses.py
python code/reverse-route-followup/packing/verify_top_sentinel.py
```

To reproduce the bounded solver runs and generated certificates:

```bash
python code/reverse-route-followup/packing/pack_shortest.py --width 4 --encoding raw
python code/reverse-route-followup/packing/pack_shortest.py --width 4 --encoding separated
python code/reverse-route-followup/packing/pack_shortest.py --width 5 --encoding separated
python code/reverse-route-followup/packing/pack_bounded.py
python code/reverse-route-followup/packing/generate_certificates.py
python code/reverse-route-followup/packing/generate_sentinel_certificate.py
python code/reverse-route-followup/packing/generate_top_sentinel.py
```

The two sentinel generators read the corresponding witnesses under
`artifacts/reverse-route-followup/alternative_results/n5_sentinel26/` and
`n5_sentinel30/`. Copies with explicit sentinel metadata are retained here
as `sentinel_26.json` and `sentinel_30.json`. Generator commands rewrite the
generated certificates under `lean/projects/reverse-route-followup/`.

To replay an archived SMT question without unpacking it permanently:

```bash
gzip -dc artifacts/reverse-route-followup/packing/separated_5.smt2.gz | z3 -in
gzip -dc artifacts/reverse-route-followup/alternative_results/n5_sentinel30/separated_5.smt2.gz | z3 -in
```

The first question is UNSAT; the second is SAT. Archives are also available
for both four-bit packing questions, the sentinel-0 two-edge detour model,
and the other alternative-encoding experiments.

To rebuild and audit Lean:

```bash
python lean/projects/reverse-route-followup/verify.py --lean /path/to/lean-4.35.0/bin/lean
```

This verifier compiles the local dependencies and follow-up modules,
audits every public theorem, and runs `lake build`. It writes build logs,
the audit source, and the verification receipt; it does not publish them.

## Conditional all-width obstruction pattern

This paragraph is a written generalization, not an additional Lean theorem.
Let `n>=3`, and suppose `p=2^(n-1)+3` and `p-2=2^(n-1)+1` are both prime.
With sentinel 0, `(p,2)` has root `2^n+6` and terminal `p*2^n`. These words
share bit `n`; their differing bits are `{1,2,n+1,2n-1}`. Flipping those bits
at the terminal gives the terminals of `(p,3)`, `(p,5)`, `(p-2,2)`, and
`(3,2)`, respectively. Every shortest predecessor is occupied, forcing the
same two-edge detour. The hypotheses hold at n=3 with p=7 and n=5 with p=19.
They fail at n=4, where p-2=9 is composite. No larger-width search was used.

## Precise limits

These are finite constructions with explicit tables. Synthesis uses known
pairs `(p,q)` and their targets. The work does not supply a polynomial-size
all-width table, efficient uniform synthesis, or a uniform selector from N.
At runtime each table uses only the current word; the table belongs to the
program description. Absorbing endpoints with incoming edges mean these
functions are not permutations of the entire word space.

Edge totals count nontrivial one-bit route moves. They are aggregate path
lengths, not reversible-circuit NCT gate counts or all arrows of a total
function including fixed-point identities. The proved lower bounds allow
arbitrary competing one-bit walks, with disjointness where stated.

The sentinel-0 impossibility concerns all-shortest disjoint packing for that
specific encoding. The final sentinel optimum concerns all 32 constant
codes for the smaller factor 2 at width five, with odd-prime code `q-1`
and one-bit cube edges fixed. Neither result is an impossibility theorem for
other encodings, arbitrary graph constructions, or efficient factoring.
