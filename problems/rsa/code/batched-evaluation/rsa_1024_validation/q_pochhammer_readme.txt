Implicit q-Pochhammer product: bounded algebra research
Public byline: Dom the Developer

Implemented operation
  Q_K(A,q) = product(1 - A*q^k, 0 <= k < K) modulo N.
  Bounds: 2 <= N <= 2^40, 0 <= K <= 2^20, gcd(q,N)=1.
  A may be a nonunit. Repeated points, q=1, and K=0 are supported.
  This implementation contains no factor search.

Files
  q_pochhammer.py                 complete bounded algebra primitive
  q_pochhammer_audit.py           deterministic correctness audit
  q_pochhammer_audit_results.json audit outcomes and dependency hashes
  q_pochhammer_plan.json          input/method plan frozen before timing
  q_pochhammer_benchmark.py       matched full-call timing driver
  q_pochhammer_benchmark.json     raw repetitions, medians and charged counts
  implicit_collision_compression.tex  complete proofs and source review
  compression_sources.json       primary references and exact applicability

Dependencies
  Reuses batch_kernel.py and geometric_batch.py unchanged from the sibling
  evaluator_batch directory. In a standalone download, those two files can
  instead be placed next to the q_pochhammer files. No external Python
  package is required. The benchmark JSON records Python/platform details.

Reproduce from this workspace's root
  python output/rsa_1024_validation/q_pochhammer_audit.py
  python output/rsa_1024_validation/q_pochhammer_benchmark.py

Public API
  from q_pochhammer import q_pochhammer_value
  value = q_pochhammer_value(1000036000099, 5, 4, 1048576)

Correctness results
  1,155 product cases passed; 984 additionally used an independent modular-
  power oracle; 120 independent polynomial-construction cases passed.
  Included 640 unit-A cases, 528 repeated-point cases and 704 nonempty tails.
  Ten invalid inputs were rejected. The largest implicit length was 2^20.

Measured full-call medians, milliseconds (three repetitions each)
  K=1,024:     implicit 0.186191; streaming 0.219632; ratio 1.180
  K=16,384:    implicit 0.718916; streaming 3.731965; ratio 5.191
  K=262,144:   implicit 3.679045; streaming 60.321114; ratio 16.396
  K=1,048,576: implicit 10.034071; streaming 245.567567; ratio 24.473

The fixed composite modulus is N=1000003*1000033, with A=5 and q=4.
Every multiplicative factor is a unit, and the scaled block polynomial has
its full degree. Each timed call includes all polynomial construction,
coefficient scaling, geometric evaluation, tail work and input validation.
No input-dependent result or polynomial is reused between calls. Counters
were collected separately after timing; they are included in the data.
The result is descriptive of one bounded algebra primitive on one host.
It is not a complete factoring benchmark and is not extrapolated to 1024 bits.

Proof conclusions
  A single rectangular baby/giant difference product is exactly one implicit
  q-Pochhammer value up to a unit multiplier. Given sufficiently large global
  order, implicit interval products also resolve aggregate gcd=N correctly.
  The combined order-guard proof compresses an explicit L-check loop to
  soft-O(sqrt L) product work, with logarithmically many gcds/inversions.
  The many coefficient-pair tasks remain: at the stated balanced public
  family parameters, Omega(r log r) pairs have only one giant offset.
  No new factoring exponent or general lower bound is claimed.
