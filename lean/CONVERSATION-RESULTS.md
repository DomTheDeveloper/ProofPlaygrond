# RSA conversation results and open proof obligations

By Dom the Developer.

The [archive check](check_rsa_archive.py) covers 626 RSA Lean paths and 98 additional Lake and toolchain files at source commit `e30075d91d3fca4964ad22962b899d90fd94ccc8`. One archive entry materializes an out-of-directory symlink.

## Source coverage

The [seven earlier recovered files](sources/recovered/), the [research record](../problems/rsa/artifacts/research-record/manifest.json) with 22 proof/status notes, RSA papers, saved conversation exports and Lean attachments supplied the claims below. The full chat-history search was unavailable. The [source crosswalk](SOURCE-CROSSWALK.md), [ATLAS source map](ATLAS_SOURCE_COVERAGE.md) and [OEIS source index](audit/oeis-source-index.json) cover earlier extraction work. The research record identifies missing companion prose for rounds X and XI.

Fifteen saved Lean files had no identical blob in the reference repository. Fourteen appear under [conversations](sources/recovered/conversations/) and one under [Research](Research/PeriodicWheelCost.lean). An existing copy of `UniformBudget.lean` supplies the dependency for `BatchAccounting.lean`.

| Saved source group | Content and scope |
| --- | --- |
| [Graphs](sources/recovered/conversations/graphs/) | `ExactlyTwoPaths` and `BitGraphConjecture` each declare `BitRouteCore`. They have independent entry points. The first describes paths using supplied factor structure. The second specifies a uniform efficiency question. |
| [Counting and costs](sources/recovered/conversations/costs/) | `FiniteRestart`, `LargeCostBounds`, `UniformComposition`, `AsymptoticLimits` and `BatchAccounting` address retry counts, materialized candidates, uniform bounds, finite-size implications and shared build charges. |
| [Coverage](sources/recovered/conversations/contracts/) | `CoverageContracts`, `PipelineContracts`, `ToyCoverage`, `CorpusCertificates` and `CoverageTransport` give list-search contracts, composition, finite educational cases and transport across representations. |
| [Arithmetic certificates](sources/recovered/conversations/certificates/) | `PublishedProducts` checks two public multiplication identities. `RecoveredCases` checks supplied numerical witnesses and imports a separate `RecoveryCertificates` module, absent from the reference Git tree. The independent integer replay checks every one of its 36 numerical claims. |
| [Periodic wheel](Research/PeriodicWheelCost.lean) | Advancing by a positive period adds precisely the length of the list of allowed residues. The generated list retains duplicate occurrences. |

## Claims in the master import graph

| Claim | Scope and evidence |
| --- | --- |
| Every power of the divisor-swap map is a translation on at most six intervals | Distinct ordered primes, natural power. The endpoints use the supplied factors. [Six intervals](PNRecovery/SixIntervals.lean), [two cycles](PnCycles.lean), [original build receipt](../problems/rsa/lean/projects/pn-recovery/receipts/verification.json). |
| The endpoint has a least-prime-factor formula for every integer at least two | Literal evaluation takes exactly the integer square root in transition calls. [Endpoint](PNRecovery/Endpoint.lean), [iterator cost](Research/PnCosts.lean). |
| Finite bounds on dyadic tree visits and periodic candidate counts | The hypotheses and units appear in [Boxes](RSA/BoundedRecovery/Boxes.lean), [Counting](RSA/BoundedRecovery/Counting.lean) and [Periodicity](RSA/BoundedRecovery/Periodicity.lean). [Source receipt](../problems/rsa/lean/receipts/bounded-recovery.json). |
| Least affine recurrence order through the first jump is exactly `q-1` | One set of rational coefficients must fit all complete windows through the jump. [New proof text](Research/PnFirstJump.lean), [PN notes, section 6](sources/recovered/pn_sequence_findings.txt). |
| Sharp rational indicator degree is the larger label-class cardinality | Both classes are finite, disjoint and nonempty. The denominator must be nonzero at the support nodes. [New proof text](Research/AtlasRationalThreshold.lean), [ATLAS notes, section 7](sources/recovered/atlas_moment_proofs.txt). |
| Distinct-semiprime inputs occur at exactly the bit lengths from three upward | Uses `2*p` and Bertrand's postulate. The explicit-output machine's uniform time bound is at least half the input length at every such length. [New proof text](Research/AdmissibleSizes.lean), [machine formulation](better.lean). |
| A fixed number of low product bits cannot decide whether the prime factors agree modulo 16 | For every fixed bit count and every size threshold there are two prime pairs above the threshold with opposite answers. Primes in residue classes 3, 35, 7 and 15 modulo `2^(k+4)` yield products congruent to 105 modulo `2^k`. [New proof text](Research/OddProductResidues.lean). |

For the first jump, the preceding entries are consecutive integers. The prediction is affine in the window start. Two successive starts force slope one and fix the intercept, so the prediction at the jump misses the nonzero gap. At order `r=q-1` only two windows remain. The rule `x[n+r] = r + (1+p-q)*x[n]` fits both.

For ATLAS, the numerator vanishes on every zero node, and numerator minus denominator vanishes on every one node. Both polynomials are nonzero. Let A and B be the monic products of linear factors for the zero and one nodes. The ratio A/(A+B) attains the bound.

## Full-period PN recurrence

The [PN notes](sources/recovered/pn_sequence_findings.txt) give a generating-function proof. A second derivation uses cyclic differences. Put `N=p*q`, `d=p-q`, `L=N-d`, and take indices modulo L. The orbit's backward difference is `x[t]-x[t-1] = 1 + d*[t=q] - N*[t=0]`, where brackets denote indicators.

Suppose the cyclic convolution `sum_j c[j]*x[i-j]` vanishes for every i. Its difference gives `N*c[i] = S + d*c[i-q]`, where S is the sum of the coefficients. Set `b[i]=L*c[i]-S`. Then `N*b[i]=d*b[i-q]`. After L shifts, `(N^L-d^L)*b[i]=0`. Since N>d and L>0, every b[i] vanishes. The common value of c[i] must also vanish since the original convolution is zero and the sum of the orbit entries is positive. Thus the L cyclic shifts are linearly independent. A shorter homogeneous recurrence would yield a dependence with one coefficient equal to one. Periodicity supplies order L.

The new [full-period Lean proof](Research/PnFullPeriod.lean) derives the two cyclic jumps from the actual orbit and uses a finite maximum and minimum to force all coefficients in a vanishing shift combination to be equal. The positive sum of the orbit forces that common coefficient to be zero. An order `r<L` would give a dependence on `r+1` distinct shifts with last coefficient one. The terminal declaration is `PnScaling.full_orbit_order : PnScaling.FullOrbitOrderClaim`. Its pinned kernel and axiom checks are pending.

### Polynomial constructions and the public input

Let b be the binary length of N. The sparse recurrence consists of the exponent L and the rule `x[t+L]=x[t]`. With N,p,q supplied, two subtractions produce its O(b)-bit description in O(b) bit operations. If only p and q are supplied, schoolbook multiplication first computes N in O(b²). A dense period has L>N/2 entries, so writing it costs at least L output operations.

Given N and an order candidate k, [acceptsPeriod](Research/PnPeriodConstruction.lean) uses one integer square root and checks the reconstructed ordered pair, product and gap. The candidate is accepted exactly when k=L on the distinct-semiprime promise. For b-bit candidates a digit-by-digit square root uses O(b) steps, each costing O(b) bit operations. Schoolbook multiplication has the same quadratic bound. These are ordinary algorithmic bit bounds. The Lean statements certify the intended arithmetic specification once compiled; a trace bound on the particular machine in `better.lean` is a separate obligation.

An equivalent pencil-and-paper test is `2 ≤ k ≤ N` with `(N-k)^2 + 4N` a square. If the square root is s, then s and d=N−k have the same parity. The integers `(s-d)/2` and `(s+d)/2` multiply to N. A factor equal to one would force k=1, excluded by the range. The converse follows from `(p-q)^2+4pq=(p+q)^2`.

At the public index t=⌊N/2⌋, one has q≤t<L, so `x[t]=t+(p-q)`. A single exact fast-forward to this index gives L by subtraction. Conversely, with L supplied the quadratic formula recovers both factors, and the [two-cycle formula](PnCycles.lean) gives random access. An N-only polynomial-time procedure producing the exact sparse order, or evaluating just this public entry, would solve the distinct-semiprime factoring problem in polynomial bit time.

For a list of s candidates of at most b bits, verification costs O(s b²), plus the cost of generating the list. A public generator with polynomial construction cost, polynomial list length and guaranteed coverage suffices. For example, with a fixed k and an explicit promise `p−q≤b^k`, the `b^k+1` integers from `N−b^k` through N (clipped to the valid range) meet these requirements. Coverage on unrestricted inputs remains open.

The [sparse relation proof](Research/PnSparsePeriod.lean) treats nonminimal recurrences too. Combine identical exponents and consider the least exponent e with a nonzero coefficient. Independence forces the coefficient sum in each residue class modulo L to vanish. Some other nonzero term therefore occurs at `e+mL` for m>0. If the support span is at most K N, then m<2K because N<2L. For a supplied s-term relation, the differences from e yield at most `(s−1)(2K−1)` proposed labels by trying the possible integer multipliers. A polynomial-time N-only generator of a valid, explicitly encoded nonzero relation with polynomial s and K would likewise suffice. Testing this finite list presupposes the promised relation and its coverage.


## Verification

At the reference commit, all 141 dependencies in the 142-module master graph matched source hashes in earlier successful compilation receipts. Its combined entry point had a different hash. The PN project used the same Lean 4.35.0 and mathlib pins as master. Four imported PN files retain their exact bytes and module names. The three bounded-counting files also match their original receipt. This accounts for 65 previously audited PN declarations beyond the original 18 and 29 bounded-counting declarations.

Eleven of the 15 recovered conversation files have [exact SHA-256 matches](audit/conversation-source-hashes.json) to records of their Lean 4.19.0 builds. The two standalone graph files cite Lean 4.35.0 in their source. The contemporaneous 4.19.0 report lists the periodic wheel and numerical cases, without individual hashes for those modules.

The original consolidation resolved 154 local modules. The three full-period and construction modules extend that graph. The combined entry point and new research modules need a fresh Lean run. The pinned runner failed to initialize during this consolidation. A static scan found no proof placeholders in the RSA files. Independent finite checks used exact integer row operations and products.

```sh
python3 lean/check_rsa_archive.py HEAD
node lean/tests/rsa_conversation_checks.mjs
cd lean
lake exe cache get
lake build Master
lake env python3 check_master.py --target Master --output /tmp/rsa-master-audit
```

| Finite check | Observations |
| --- | ---: |
| Distinct prime pairs from 2 through 19 | 28 |
| Rational first-jump linear systems | 161 |
| Full-rank cyclic orbit matrices of period at most 50 | 15 |
| Literal powers tested for at most six intervals | 4,930 |
| Low-bit collision constructions | 45 |
| Bit lengths tested | 24 |
| Nonconstant ATLAS labelings on two through nine nodes | 1,004 |
| Supplied proper-product identities in `RecoveredCases` | 18 |
| Supplied square identities in `RecoveredCases` | 18 |
| Distinct-semiprime orbits for midpoint and unique-label checks | 136 |
| Candidate labels checked by both the pair and square tests | 88,694 |
| Literal cyclic first differences checked, including wrap | 85,486 |
| Sparse relations with tested multiplier bounds | 544 |

## Paths forward

- Run the pinned kernel and axiom audit on the new full-period proof. For the public-input construction, derive a polynomial-size candidate list with a proved inclusion of the true period.
- Port the incidence rank and ordered-state width results in [the rank notes](sources/recovered/atlas_rank_proofs.txt), and the one-sided CDF error in [the moment notes](sources/recovered/atlas_moment_proofs.txt).
- Port the [quantized counting obstruction](../problems/rsa/artifacts/research-record/round_viii/audit/proof_notes.txt), [fixed-degree mixed floor moments](../problems/rsa/artifacts/research-record/round_ix/floor_theory/polynomial_floor_moment_closure.txt), and [periodic floor-profile block bound](../problems/rsa/artifacts/research-record/round_xii/periodic_cover_bound.txt). Each written proof has a restricted mathematical scope.
- The root question in [better.lean](better.lean) needs one machine with a proved bound on complete executions from the public input. Constructing an efficient PN endpoint evaluator from that input remains open.
