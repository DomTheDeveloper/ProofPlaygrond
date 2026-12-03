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

`PnScaling.FullOrbitOrderClaim` specifies this rational result. `periodic_scaled_zero` and `full_orbit_order_attained` supply Lean proof text for the scaling step and upper bound. The lower bound still needs a Lean derivation connecting the convolution to the actual orbit.

## Verification

At the reference commit, all 141 dependencies in the 142-module master graph matched source hashes in earlier successful compilation receipts. Its combined entry point had a different hash. The PN project used the same Lean 4.35.0 and mathlib pins as master. Four imported PN files retain their exact bytes and module names. The three bounded-counting files also match their original receipt. This accounts for 65 previously audited PN declarations beyond the original 18 and 29 bounded-counting declarations.

Eleven of the 15 recovered conversation files have [exact SHA-256 matches](audit/conversation-source-hashes.json) to records of their Lean 4.19.0 builds. The two standalone graph files cite Lean 4.35.0 in their source. The contemporaneous 4.19.0 report lists the periodic wheel and numerical cases, without individual hashes for those modules.

The enlarged master entry point resolves 154 local modules. The four new research modules and this combined entry point need a fresh Lean run. The pinned runner failed to initialize during this consolidation. A static scan found no proof placeholders in the RSA files. Independent finite checks used exact integer row operations and products.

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

## Paths forward

- Complete the cyclic-convolution lower bound in Lean for the full-period order.
- Port the incidence rank and ordered-state width results in [the rank notes](sources/recovered/atlas_rank_proofs.txt), and the one-sided CDF error in [the moment notes](sources/recovered/atlas_moment_proofs.txt).
- Port the [quantized counting obstruction](../problems/rsa/artifacts/research-record/round_viii/audit/proof_notes.txt), [fixed-degree mixed floor moments](../problems/rsa/artifacts/research-record/round_ix/floor_theory/polynomial_floor_moment_closure.txt), and [periodic floor-profile block bound](../problems/rsa/artifacts/research-record/round_xii/periodic_cover_bound.txt). Each written proof has a restricted mathematical scope.
- The root question in [better.lean](better.lean) needs one machine with a proved bound on complete executions from the public input. Constructing an efficient PN endpoint evaluator from that input remains open.
