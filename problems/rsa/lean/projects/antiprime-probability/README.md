# Exact probabilities for the quadratic antiprime probe

By Dom the Developer. Companion to [Sharp success bounds for quadratic norm-one splitting of semiprimes (PDF)](../../../papers/antiprime-probability/paper.pdf).

N is a product of distinct odd primes and D is coprime to N. In the quadratic algebra with t² = D, draw a uniform unit w and form z = w / conjugate(w). A power of z that equals the identity on exactly one prime component exposes a factor by a gcd. All repeated probes below are independent.

## The structured family

Suppose s = 8j+7 and t = 2s−3 are both prime, D=2, and m=(s−1)/2. The local norm-one groups have orders 2m and 4m. The public exponent is E=N+1=2m(4m+1), with m odd. The probe checks E/2 and E. For uniform generator indices x and y it fails exactly when y=2x modulo 4. For every fixed x exactly one quarter of the right indices fail. On failure both components are already the identity at E.

Thus success is exactly 3/4 conditional on a uniform norm-one point, at every bit width supporting a member of this family. For r probes it is 1−4^(−r). Eight probes give 65,535/65,536. The theorem makes no prime-pair existence assertion at every width.

The implementation can also succeed when the proposed norm is a nonunit on exactly one side. It retries if both sides are nonunits. Let U=(s−1)²(t²−1) count unit/unit draws and V=(s−1)²+(2s−1)(t²−1) count early successes. A counted attempt succeeds with probability (3U/4+V)/(U+V), strictly above 3/4. At N=77 it is exactly 403/493.

## A 16-bit counterexample

39,203=197·199 has exactly 16 bits. With D=2 both norm-one groups have order 198. Their first dyadic identity times differ with probability 1/2. Both reach the identity by E, so further powering cannot help. Lean enumeration gives exactly 99 points of each sign in each local quadratic ring at the odd checkpoint. The sampler's success probability per counted attempt is 1,960,001/3,880,997.

## A sharp universal theorem

Write the signed local orders as m₁,m₂, their gcd as g, their reduced orders as a=m₁/g and b=m₂/g, and the power of two dividing g exactly as 2^e. Raising to the public exponent E=N−Jacobi(D,N) has kernel of order g on each side. The resulting image orders a,b are coprime. At stage budget L, apply the largest power of each prime at most L, checking for an identity split after each block. Their product K is lcm(1,…,L).

If either reduced order divides K, the exact uniform success probability is 1−(1+2/4^e)/(3ab). At least one side dies by K. A prime-power block cannot kill two live components of coprime orders. Failure therefore requires both residual points to be identities already (probability 1/(ab)), with equal dyadic orders. The latter tie probability is (1+2/4^e)/3. If ab≥2 the one-probe lower bound is 3/4, with equality exactly at ab=2 and e=1. At ab=2 the rate 5/6−1/(3·4^e) increases strictly with e.

For a product below 2^(2h), h≥1, choose L=2^(h−1). The smaller prime q is below 2^h. Both signed orders are even, so the reduced order attached to q is at most (q+1)/2≤L. It divides K. Thus one uniform probe succeeds with probability at least 1/2 and two independent probes with at least 3/4. The 16-bit example attains both bounds. For n=2^k bits with k≥1, substitute h=2^(k−1). The sufficient budget at n=4096 is 2^2047. It grows exponentially in the input length.

## One probe after a square test

Keep the same public budget. If ab=1, the two signed orders are equal. For p>q this forces p−1=q+1, so p=q+2 and N+1=(q+1)². First check whether N+1 is a square t²; when it is, return t−1 and t+1. Otherwise ab≥2 and one uniform norm-one probe has success probability at least 3/4. This bound is sharp even at 16 bits. The product 55,277=167·331 belongs to the structured family, misses the square test, and attains exactly 3/4 on the uniform probe. The square test is a modification of the earlier algorithm.

## First successful budget

The [follow-up paper](../../../papers/antiprime-budget-threshold/paper.pdf) proves an exact threshold for three-quarter success. Write Q(m) for the largest full prime power in m, with Q(1) = 0. For ab ≥ 2 the first successful budget is min(Q(a), Q(b)). At every smaller budget the uniform success rate is strictly below 2/3. With D = −3, the square precheck and gcd(N, 3) give the three-quarter guarantee at floor((isqrt(N) + 1)/6).

| Statement | Declaration |
| --- | --- |
| Three-quarter threshold and strict gap on uniform group samples | [BudgetThreshold.actual_probability_threshold](BudgetThreshold.lean) |
| Exact first crossing on the grouped public schedule | [MinimumBudget.probability_first_crossing](FirstSuccess.lean) |
| Reciprocity and equal orders for the −3 twist | [Eisenstein.equal_orders_iff_twins](EisensteinBudget.lean) |
| Actual samples at the improved product and bit-width budgets | [Eisenstein.actual_sqrt_probe and actual_width_probe](EisensteinProbe.lean) |
| Largest common fixed divisor obtainable for all sufficiently large primes | [FixedDivisor.six_is_largest](FixedDivisor.lean) |
| A large prime dividing just one local order bounds the success rate | [Obstruction.actual_probability_lt](Obstruction.lean) |
| Arbitrarily large prime pairs obstruct every sign at any fixed stage cutoff | [HardFamily.all_signs_arbitrarily_large](HardFamily.lean) |
| All six large primality certificates and 4,096-bit all-sign probability ceiling | [CertifiedWitness.fixture_primes and verified_all_signs](Verified4096.lean) |
| Two-event counting inequality and compatible-pair existence | [MomentBound.rough_card_lower and exists_pair_outside_exclusions](MomentBound.lean) |

The paper uses Bombieri–Vinogradov and Mertens’ theorem to quantify the obstruction at each sufficiently large bit width. Those analytic estimates are proved on paper. A separate [4,096-bit certificate](../../../papers/antiprime-budget-threshold/obstruction_4096.json) and [standalone verifier](../../../papers/antiprime-budget-threshold/verify_4096.py) independently reproduce the same finite example. Lean checks its 16 modular conditions using binary modular exponentiation. The final probability theorem has no primality-oracle hypotheses. Run `python3 verify_4096.py` and `python3 check_examples.py` from the follow-up paper's directory.

## General sieves for semiprime factor recovery

The [paper](../../../papers/general-sieves/paper.pdf) uses this same project. The full replay below checks the observation and Set Cover results, modular sum and CRT theorems, exponent-test classification, batched gcd extraction, Fermat windows and trace identities. [GeneralSieve.lean](GeneralSieve.lean) gives the complete sound-rule enumeration. [RectangleSieve.lean](RectangleSieve.lean) proves when an additive candidate cover returns a proper factor, including a column whose gcd is N.

After the dependency cache is installed, run `bash verify.sh sieves` for the focused replay and [axiom report](SieveAudit.lean).

The [C++ replay and 4,096-bit controls](../../../papers/general-sieves/README.md) include both product-only recovery and searches with explicit side information. For the window example, the supplied residue 1 modulo 6 over [7,44] exposes 13 as a factor of 221.

## Public candidate covers

The [follow-up paper](../../../papers/public-factor-covers/paper.pdf) develops first weighted midpoints, exponential sum matching, geometric candidates and sparse multiples. Run `bash verify.sh public-covers` for the [focused theorem audit](PublicCoverAudit.lean). The population transfer theorems certify the deduction from moment estimates. The number-theoretic estimates are supplied on paper.

## Multiplier selection from the product

The [paper](../../../papers/weight-selection/paper.pdf) gives two product-only selectors and a sharp worst-case bound on consecutive weighted midpoint checks. Run `bash verify.sh weights` for the [theorem audit](WeightSelectionAudit.lean). [RoundedAnchor.lean](RoundedAnchor.lean) proves the public decoder recovers a divisor under explicit inequalities. [Envelope.lean](Envelope.lean) proves the two-neighbor reduction and [DepthUpper.lean](DepthUpper.lean) proves the uniform geometric upper bound. The prime counts and the matching asymptotic lower bound on prime products are proved in the paper.

## Constructive first-checkpoint recovery

The [paper](../../../papers/constructive-sieves/paper.pdf) gives an explicit semiprime recovery algorithm and a separate one-weight family. Run `bash verify.sh constructive` for the [theorem audit](ConstructiveSieveAudit.lean). [AllSemiprimes.lean](AllSemiprimes.lean) defines the all-range search and the function returning the ordered factor pair.

## Verify

The project pins Lean 4.35.0 and mathlib at commit 56a005855ea17e0b0958f73ec801ae140b0a1679. With elan and Lake installed, run these commands from the project directory.

~~~sh
lake exe cache get
bash verify.sh
~~~

The script recompiles every listed module and reports the axioms of the paper's headline theorems. The formal experiments use uniform elements of finite groups and an independent product space for repetitions. A software random-number generator is outside that model.

| Paper statement | Main Lean declaration |
| --- | --- |
| Exact probability at every finite residual budget (Theorem 1) | [Antiprime.FiniteBudgetLaw.success_probability](FiniteBudgetLaw.lean) |
| Exact 3/4 on the aligned family and 1/4 failure conditional on a fixed left point (Theorem 2) | [Antiprimes.ActualGroups.three_quarters and Antiprime.Cyclic.winning_right_points](AntiprimeProbability.lean) |
| Width-dependent budget, one- and two-sample bounds, and square precheck (Theorem 3) | [Antiprime.PublicBounds.public_schedule_bounds](PublicBounds.lean) |
| Concrete 16-bit witnesses and counted sampling examples | [Antiprime.Twin and Antiprimes.Counterexample](AntiprimeProbability.lean) |

The full-budget formula counts the predicate defined in [Chain.lean](Chain.lean). Its proof combines the disjoint failure cases in [ArbitraryBudget.lean](ArbitraryBudget.lean), the number of tied points in the public-power kernels in [CoveredGroups.lean](CoveredGroups.lean), and the stage gcd calculation in [OrderArithmetic.lean](OrderArithmetic.lean).

For a smaller entry point, `lean AntiprimeCore.lean` uses only Lean's standard library. It proves the exact six-of-eight count, the public width bound, and several count inequalities. The main file adds the prime arithmetic, the group-theoretic interpretation, the concrete counterexample and the general stage results.

Background: N. Suwa, *Some Remarks on Lucas Pseudoprimes* (2012). https://doi.org/10.18926/mjou/47190
