# Sentinel at the top of the range

Author: Dom the Developer

## Final five-bit result

Using code 30 for the smaller prime 2 and code `q-1` for every odd smaller
prime gives a complete family for all 55 distinct ordered prime pairs below
32. Every route is Hamming-shortest. The family uses **316 nontrivial edges**,
has maximum route length **9**, and visits **371 distinct ten-bit words**.
An explicit next-word function implements all routes with absorbing terminals.

The stronger result is **316 is the exact aggregate optimum over all 32
constant codes for the smaller prime 2**, keeping the odd-prime code `q-1`
and the one-bit cube edge relation fixed. This improves the earlier optimum
318 over the six nonprime-successor constants. It does not optimize over
arbitrary encodings of the odd primes or arbitrary graph edge relations.

## Encoding valid at every width

For base `b>=4`, take the code `c=b-2`. For every ordered pair
`2<=q<p<b`, define

`E_b(p,q)=b*p + (if q=2 then b-2 else q-1)`.

If `q!=2`, the ordering gives `q-1<b-2`. Hence the top code never collides
with another smaller-factor code. This holds regardless of whether `b-1`
is prime. The encoded fields recover the pair:

`p=E/b; q=(if E%b=b-2 then 2 else E%b+1)`.

`TopSentinel.lean` proves this inverse, injectivity on ordered pairs, and
the `2n`-bit bound when `b=2^n` for every `n>=2`. It also proves that prime-pair
terminals cannot equal any promised prime-product root at the same width.
These are all-width encoding results. The explicit route construction in
this module is at width five.

## Why 316 is globally minimal within the constant-code family

Lean evaluates the sum of endpoint Hamming distances for every `c:Fin32`.
For all `c!=14`, the sum is at least 316. This check includes odd constants
and constants that cannot support a valid disjoint family.

Constant 14 has Hamming sum 314, but the earlier formal obstruction proves
that two pairs must each take two additional steps: `(17,2)` from 34 to 558,
and `(19,2)` from 38 to 622. All shortest predecessors are other required
roots or terminals. Thus every disjoint c=14 family needs at least 318 edges.

Every constant therefore has lower bound at least 316. The c=30 family
attains 316, proving the exact optimum. No classification of feasible
constants or trusted solver optimization is needed.

## Actual factor recovery

Let `T=next30`. For every promised input `N=p*q`, nine fixed applications
produce its encoded terminal:

`z=T^9(N); p=z/32; q=(if z%32=30 then 2 else z%32+1)`.

The theorem `recover30_both_factors` proves this returns the original pair
using ordinary divisor primality. Shorter paths remain at their fixed
terminals during the extra applications. Every transition depends only on
the current word, and every in-range transition is either one bit or fixed.

## Proof names and checks

All declarations are in `ReverseRoutePacking.TopSentinel`:

- `top_unpack_every_width`, `top_fits_every_width`, `top_packed_injective`,
  and `top_terminals_not_products` establish the general encoding properties.
- `paths30_verified`, `vertices30_disjoint`, `paths30_shortest`, and
  `statistics30` certify the complete finite family.
- `decoder30_correct`, `decoder30_nine_steps`, and `recover30_both_factors`
  establish the current-word decoder and actual two-factor recovery.
- `all_constants_hamming_except14` and `all_constants_aggregate_lower_bound`
  prove the lower bound for all 32 constants.
- `all_constants_exact_optimum` combines the lower bound and attaining family.

The module imports the previously checked `SentinelCertificates` and
`SentinelEncoding`. Existing Lean modules were left unchanged.
`generate_top_sentinel.py` reproduces the finite section from the archived
SAT witness. `verify_top_sentinel.py` independently checks the witness and
all 32 Hamming sums without importing the solver. `TopSentinel.manifest.json`
and `TopSentinel.axioms.log` record the compiled source and theorem audit.

The construction is a finite table. Its synthesis uses the known factor
pairs and targets. The all-width encoding theorem does not supply a uniform
efficient all-width routing algorithm, and the 316-edge metric is not a
circuit gate count. The absorbing next-word function is not a permutation.
