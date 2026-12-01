# Independent implementation review

## One defect found and fixed

The initial `sum_extraction.py` initialized the `covered_sum_through` field using
an integer-half-sum argument before its even-input branch. For N=12 and requested
sum interval [0,7], it returned `unsupported_even`, no pair, and coverage through
7. The proper split 3 × 4 has sum 7, so that coverage would be false.

This was reported to the implementation author. The author changed the even
branch to set `covered_sum_through = sum_low - 1` and
`half_sum_interval = None`, and added the regression. The reviewer did not edit
the implementation file.

No other correctness defect was found in the reviewed revisions.

## Observed independent checks

| Scope | Checks | Result |
|---|---:|---|
| Existing packed prime-square masks | 1,005 blocks / 21,558 scalar positions | Passed |
| Existing dyadic/prime-square true-factor survival at large integer sizes | 1,000 arbitrary odd-factor pairs, factors up to 1,024 bits | Passed |
| Existing progression layout | 288 windows, including huge starts and nonunit rows | Passed |
| New default extractor budgets and prefix coverage | 19,440 odd-input queries | Passed |
| New CRT join/scan against scalar survivor counts | 800 cases | Passed |
| New CRT exact-output budget semantics | 3,200 cases | Passed |
| CRT endpoints at positive/negative 700-digit offsets | 10 cases | Passed |
| Optional higher-power prefix layouts | 320 windows / 82,571 scalar positions | Passed |
| Optional higher-prefix selections actually different from baseline | 22 windows | Passed |
| Optional higher-prefix budget and coverage semantics | 1,600 queries | Passed |
| Optional higher-prefix constructed known-pair cases | 16 cases with size settings 128–2,048 | Passed |
| Direct-count additional odd-prime-power rows | 50 | Passed |
| Direct-count additional dyadic rows through 2^16 | 48 | Passed |
| Recorded direct-count model cardinalities and exact mean fractions | 112 = 28 targets × 4 models | Passed |
| Independently reconstructed wheel-optimization choices | 1,440 = 720 each for RSA-280 and RSA-2048 | Passed |

The JSON records retain the exact source hashes of the versions actually
reviewed. Default-extractor checks were on hash
`372191f0fd6342fe578c607d42e51360fd691c02c0b253a49115051416841712`;
the subsequent optional higher-prefix checks were on
`08fa0bda05e851bddb29beccb7ccec24ec2257506828901d6410ec24a7f6c392`.
Both revisions contain the even-input fix. The higher-prefix revision preserves
the default selection when the new optional parameters remain zero.

The constructed large-factor cases are correctness cases, not random prime
challenges, and their supplied narrow intervals use known factors in validation.
They establish arbitrary-precision behavior and coverage safety, not prediction
of an unknown RSA factor sum.

## Mathematical and semantic observations

- Every returned proper split is verified by integer arithmetic and checked
  against the caller's requested sum interval.
- Budgets on screening blocks and exact square tests permit public small-prime
  division. Zero square tests do not mean zero work.
- Contiguous warmup blocks can advance a certified prefix up to just before an
  untested survivor. Progression slabs advance coverage only after all lanes
  in that slab complete. The latter is conservative when a budget interrupts
  the slab.
- `exhausted` concerns the declared interval. The balanced interval is complete
  only under the stated factor-ratio promise. A budget stop is `unknown`.
- Optional higher-power prefixes retain exact square witnesses and produce
  candidate sets contained in the baseline local-screen sets. Their planned
  block/cell objective includes the baseline as a candidate; it is not a proof
  of fastest total wall time or global optimality.
- The cyclic CRT join covers wraparound and repeated periods without duplicate
  scalar outputs. Its runtime explicitly includes every emitted candidate;
  table-size square roots are not substituted for execution cost.

## Direct finite-count review

The odd-prime recurrence was checked against the independently derived form

    c(p,e) = p^(e-1)(p-1)/2                         when chi_p(N) = -1,
    c(p,e) = p^(e-1)(p-3)/2 + 2
             + (p-1) sum_{j=1..floor((e-1)/2)} p^(e-2j-1)  when chi_p(N) = +1.

The second expression counts the ordinary residue classes plus the square
discriminant values in the two tangent classes. For the 2-adic class N ≡ 1 mod
8, the review used the separate closed expression

    c(2,e) = (2^(e-4) + 8 + 2(e mod 2))/3, e >= 5,

with the small exponents and other three odd classes treated separately. Direct
unit-fiber enumeration checked these formulas at exponents above the original
finite-check range.

Every recorded integer `classes` is an exact full-period cardinality computed
without enumerating that enormous period. `width * classes / modulus` is
correctly labeled the mean over translated intervals. The output does not claim
that this mean is the exact survivor count in the particular N-derived interval.
The 720-choice search is explicitly limited to its declared grid and marked as
not globally optimal. No correction was required in `direct_counts.py`.

Reproduction scripts: `independent_review.py`, `independent_higher_review.py`,
and `independent_count_review.py`. All review artifacts stayed in scratch;
repository publishing is left to the parent.
