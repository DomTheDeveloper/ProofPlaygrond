# Quadratic residues and certified interval decisions

This separate Mathlib project contains **220 completed public theorems in twenty-three modules**, with **273 public named declarations** and **fifteen private helpers**. It formalizes classical finite-field counting, translation symmetry, the Chinese remainder theorem (CRT), and exact interval information for the predicate

\[
A_m(K)=\{x\in\mathbb Z/m\mathbb Z:\exists y,\ y^2=x^2-4K\}.
\]

Zero is included as a square. The main period theorem says that, for an **odd squarefree modulus** and a **unit parameter** `K`, the least positive period of this Boolean acceptance predicate is exactly the modulus. The prime-field count is exactly $(p+\chi_p(K))/2$ when $K\ne0$. These are proofs about a specified modular predicate; they supply no new factoring algorithm or practical RSA performance claim.

The interval results identify the information missing from a full-cycle count: two endpoint prefix terms. A complete count alone cannot supply them, even within the quadratic family modulo seven. The exact character-sum identity exposes the corresponding incomplete arithmetic sum. A separate adaptive-oracle theorem proves that a universally exact counter for arbitrary Boolean predicates must query every coordinate; its universal-predicate premise does not apply automatically to structured arithmetic families.

[Prime-field proofs](PrimeField.lean) · [Prime translation proofs](TranslationStabilizer.lean) · [CRT proofs](CRTCount.lean) · [Squarefree period theorem](SquarefreePeriod.lean) · [Integrated count theorem](QuadraticResidueStructure.lean) · [Bounded checks](receipts/bounded-checks.json) · [Checker transcript](receipts/bounded-output.txt)

[Interval identities and sharp bounds](IntervalCounts.lean) · [Incomplete character sums](IncompleteSums.lean) · [Adaptive exact-count query bound](OracleCount.lean) · [Independent interval checks](receipts/interval-checks.json)

[Verified source hashes and declaration inventory](receipts/verification.json) · [Complete public-declaration axiom report](receipts/axioms.txt) · [Generated audit](Audit.lean)

## Completed implication criteria

The [exact-decision guide](DECISION_CRITERIA.md) connects actual divisor counts in neighboring floor sums, certified paired-error precision below one half, and an abstract logarithmic-depth witness-isolation trace with complete supplied work charges. A terminal theorem gives the smaller-prime threshold from a certified paired estimate. These are completed conditional proofs; no efficient estimate-producing procedure, arithmetic interval oracle, or unconditional factoring-time bound is supplied.

[Divisor boundary](DivisorBoundary.lean) · [Approximation precision](CharacterApproximation.lean) · [Certified divisor decisions](CertifiedDivisorDecision.lean) · [Isolation trace and declared work](IntervalDecisionCost.lean) · [31,052 bounded checks](receipts/decision-checks.json)

## Completed block certificates and evaluator audit

The [evaluator guide](EVALUATOR_AUDIT.md) supplies a finite scalar certificate for excluding every denominator in an affine progression, with exact paired quotients. A constructed infinite family gives arbitrarily long blocks below the square-root cutoff with distinct quotients. A necessary size theorem also limits each block to square-root order in its cutoff: a full explicit cover using only these certificates and a small residual list therefore needs many records. Two complementary audits rule out equal-quotient grouping as a saving on that range and the harmonic main-term surrogate as a half-unit certificate from cutoff seven onward. The representation bound leaves implicit families and other arithmetic methods outside its scope.

[Affine certificates](AffineBlockCertificate.lean) · [Quotient groups](QuotientPlateaus.lean) · [Harmonic residual](HarmonicBoundary.lean) · [366,183 independent finite checks](receipts/evaluator-checks.json)

## Completed varying-family and bilinear extension

The [varying-family guide](VARYING_FAMILIES.md) supplies a finite certificate
for rows whose denominator step and quotient drop both change. Two endpoint
certificates and five quartic Bernstein controls imply all intermediate
exclusions and exact paired quotients. An unscaled bilinear product identity
holds over every commutative ring while preserving index multiplicities.
The balanced construction size, evaluation count, and tail count have a
combined square bound below `16*K` for a rectangle with `K` indexed entries.
The guide separately derives the scalar aggregation cost using established
polynomial algorithms and identifies the remaining construction and global
coverage obligations.

[Varying certificates](VaryingAffineFamily.lean) · [Bilinear products](BilinearRectangle.lean) · [Construction size bounds](BilinearBudget.lean) · [Fixed checks](receipts/varying-checks.json)

## Package and proof scope

The [implicit-family extension](IMPLICIT_FAMILIES.md) certifies every row of
an affine rectangle from two endpoint block certificates and counts its
distinct image with an exact gcd-normalized formula. Its phase-rigidity and
clipped-cardinality theorems establish the geometric limitation: any set of
certified denominators sharing the target, step, and quotient drop has
cardinality squared below `16*t` at a square-root cutoff `t`. Supplied-family
verification and useful-family construction are separate tasks.

[Endpoint families](ImplicitAffineFamily.lean) · [Exact distinct coverage](ImplicitCoverageCount.lean) · [Phase rigidity](ImplicitFamilyRigidity.lean) · [Clipped coverage bound](ImplicitGroupWidth.lean) · [Finite checks](receipts/implicit-checks.json)

| Module | Public theorems | Public declarations | Completed results |
| --- | ---: | ---: | --- |
| [PrimeField](PrimeField.lean) | 12 | 15 | Exact square-acceptance cardinality in every finite field of characteristic different from two; prime specialization, nonempty/proper bounds, and the zero-parameter boundary. |
| [TranslationStabilizer](TranslationStabilizer.lean) | 11 | 13 | Nonzero translation invariance forces a function on a prime residue field to be constant. Natural and integer periods of a nonconstant function are exactly the multiples of the prime. |
| [CRTCount](CRTCount.lean) | 17 | 20 | Exact product cardinalities, componentwise translation invariance, modular square acceptance under CRT, and lengths of complete explicit enumeration lists. |
| [SquarefreePeriod](SquarefreePeriod.lean) | 6 | 6 | Exact prime-parameter classification and the full-period theorem for every odd squarefree modulus with a unit parameter, including natural, integer, and least-positive formulations. |
| [OracleCount](OracleCount.lean) | 4 | 10 | Transcript invariance under agreement on the queried path; exact counting of arbitrary Boolean predicates requires every coordinate on every evaluation. |
| [IntervalCounts](IntervalCounts.lean) | 19 | 23 | Exact cycle/remainder and interval identities; sharp partial-block bounds with general attainment; impossibility of recovering a boundary count from the period total alone. |
| [IncompleteSums](IncompleteSums.lean) | 8 | 11 | Exact incomplete character-sum balance, both algebraic reconstruction directions, complete-sum specialization, and an actual quadratic-family counterexample modulo seven. |
| [DivisorBoundary](DivisorBoundary.lean) | 9 | 11 | Neighboring floor sums count actual divisors; a distinct-prime product gives an exact zero-or-one prefix threshold below its square root. |
| [CharacterApproximation](CharacterApproximation.lean) | 26 | 26 | Sharp rational precision and one-sided decision certificates; exact common-bias cancellation and preservation of endpoint integer information. |
| [CertifiedDivisorDecision](CertifiedDivisorDecision.lean) | 4 | 4 | Paired floor-sum estimates with certified residual difference below one half decide actual divisor existence and the smaller-prime prefix threshold. |
| [IntervalDecisionCost](IntervalDecisionCost.lean) | 13 | 21 | Certified mathematical traces isolate a witness in literal ceiling-logarithmic decision depth; complete supplied-work bound and necessary-filter counterexample. |
| [QuotientPlateaus](QuotientPlateaus.lean) | 6 | 6 | Both neighboring quotient maps are injective below the square-root cutoff; literal equal-value grouping has one group per denominator. |
| [HarmonicBoundary](HarmonicBoundary.lean) | 9 | 11 | Exact harmonic/remainder decomposition and paired error; universal failure of the specified main-term surrogate on promised prefixes from cutoff seven. |
| [AffineBlockCertificate](AffineBlockCertificate.lean) | 10 | 13 | Finite curvature and endpoint certificates imply block exclusion and exact paired quotients; concrete and infinite constructed-family examples. |
| [AffineBlockSize](AffineBlockSize.lean) | 6 | 6 | Necessary full-block and clipped-prefix width bounds; constructed-family cutoff scaling. The explicit-cover count consequence is derived in the guide. |
| [ImplicitAffineFamily](ImplicitAffineFamily.lean) | 7 | 8 | Two endpoint block certificates imply every affine row, all represented exclusions, and exact paired quotients; a nonflat example is supplied. |
| [ImplicitFamilyRigidity](ImplicitFamilyRigidity.lean) | 6 | 6 | Common phase strip, nonzero-drift row bound, and collapse of adjacent families to a single block. |
| [ImplicitCoverageCount](ImplicitCoverageCount.lean) | 3 | 5 | Gcd-normalized distinct image cardinality and exact clipped count, including repeated rows and empty overlap rectangles. |
| [ImplicitGroupWidth](ImplicitGroupWidth.lean) | 11 | 13 | Clipped point geometry and distinct cardinality squared below `16*t`, with a direct endpoint-family corollary. |
| [VaryingAffineFamily](VaryingAffineFamily.lean) | 9 | 14 | Five quartic controls and endpoint certificates imply all varying-step rows, exclusions and paired quotients; checked variation and prime-support examples. |
| [BilinearRectangle](BilinearRectangle.lean) | 15 | 20 | Shifted product-image identities, multiplicity-preserving unscaled block aggregation, degree bounds, and exact prime-support/unit corollaries over commutative rings. |
| [BilinearBudget](BilinearBudget.lean) | 7 | 9 | Balanced polynomial-factor, evaluation and tail counts for arbitrary positive rectangle aspect ratios; their combined square is below `16*K`. |
| [QuadraticResidueStructure](QuadraticResidueStructure.lean) | 2 | 2 | Identification of the prime-field and residue-ring sets; exact two-prime character count. |
| **Total** | **220** | **273** | Four private helpers occur in `PrimeField`, one in `CharacterApproximation`, nine in `ImplicitCoverageCount`, and one in `BilinearRectangle`; they are excluded from both public columns. |

These counts describe this package's declarations, not imported Mathlib theorems or automatically generated declaration names. The package is separate from the [337-theorem Std-only generalized-sieve library](../generalized-sieve/README.md). Adding this project does not change that library's dependencies.

## 1. Exact prime-field counts

Let $F$ be a finite field of characteristic different from two, let $q$ be its cardinality, and let $K\in F$ be nonzero. Write

\[
A_K=\{x\in F:\operatorname{IsSquare}(x^2-4K)\},\qquad
Z_K=\{x\in F:x^2=4K\}.
\]

The [PrimeField](PrimeField.lean) theorems establish

\[
2\lvert A_K\rvert=q-1+\lvert Z_K\rvert,
\qquad
\lvert Z_K\rvert=1+\chi_F(K),
\]

and consequently

\[
2\lvert A_K\rvert=q+\chi_F(K),\qquad
\lvert A_K\rvert=\frac{q+\chi_F(K)}2,\qquad
0<\lvert A_K\rvert<q.
\]

Here $\chi_F(K)$ is Mathlib's quadratic character: it is $1$ on nonzero squares and $-1$ on nonsquares. The cleared root-fibre identity uses natural cardinalities. The character identities use integer casts, and the displayed division is exact integer division. The primary names are `two_mul_card_accepted_eq`, `card_zeroDiscriminant_eq`, `two_mul_card_accepted_eq_quadraticChar`, `card_accepted_eq_quadraticChar`, and `card_accepted_pos_lt`.

The proof counts the curve $y^2=x^2-4K$ in two ways. Its points are in bijection with the nonzero elements of the field, so there are $q-1$ points. Over an accepted coordinate, a nonzero discriminant contributes two square roots and a zero discriminant contributes one. Mathlib's square-root count supplies the character correction. This is a formalization of the classical argument.

For `ZMod p`, the wrappers assume `[Fact p.Prime]`, `p ≠ 2`, and `K ≠ 0`. The zero parameter has a separate theorem: `acceptedResidues_zero` proves that every coordinate is accepted. The nonzero-parameter formula is not applied at zero.

## 2. Why a nonconstant prime predicate has full period

The [TranslationStabilizer](TranslationStabilizer.lean) results apply to any function on `ZMod p`, with any codomain. For prime $p$, every nonzero translation generates the additive group. Invariance under such a translation therefore makes the function constant.

`prime_translation_period_iff_zero` requires an explicit witness that two function values differ. Its set version, `prime_nonempty_proper_translation_iff_zero`, requires a nonempty proper subset. These hypotheses exclude the empty and full subsets, both of which are invariant under every translation. The abstract translation results include $p=2$; oddness enters through the quadratic-character count.

Combining the prime count with this translation result gives the complete prime case in [SquarefreePeriod](SquarefreePeriod.lean):

\[
\operatorname{SquareTranslationPeriod}(p,K,h)
\quad\Longleftrightarrow\quad K=0\ \text{or}\ h=0
\]

for odd prime $p$, where $h$ is a residue class. Thus a nonzero parameter has only the zero residue translation as a period. For the sequence indexed by natural or integer coordinates, the same condition says that the integer shift is divisible by $p$.

## 3. Exact CRT counts and their assumptions

For positive coprime moduli $m,n$, CRT identifies a residue modulo $mn$ with its two component residues. [CRTCount](CRTCount.lean) proves that a supplied product of finite component sets has exactly the product of their cardinalities. This count needs no nonemptiness assumption.

The polynomial is preserved by the CRT ring equivalence, and a pair is a square exactly when both coordinates are squares. Therefore `residueSquareSet_crt` and `card_residueSquareSet_crt` prove

\[
A_{mn}(K)\cong A_m(K_m)\times A_n(K_n),\qquad
\lvert A_{mn}(K)\rvert=\lvert A_m(K_m)\rvert\,\lvert A_n(K_n)\rvert.
\]

The CRT translation theorem for arbitrary component sets requires **both sets to be nonempty**. Otherwise an empty product can conceal the translation behavior of the other component. Modular square-acceptance sets meet this premise automatically: `residueSquareSet_nonempty` uses the identity $(K+1)^2-4K=(K-1)^2$ in the residue ring.

For coprime odd primes $p,q$, with $K$ nonzero in both component fields, the integrated theorem [`two_prime_square_count`](QuadraticResidueStructure.lean) gives the exact integer identity

\[
4\lvert A_{pq}(K)\rvert
=\bigl(p+\chi_p(K_p)\bigr)\bigl(q+\chi_q(K_q)\bigr).
\]

The primes and the CRT hypotheses are parameters of the theorem. This identity does not discover a decomposition of an unknown modulus.

Two further theorems have a precise output representation premise. `crt_enumeration_length` says that **a list containing every element of the CRT set** has length at least the product cardinality. `crt_nodup_enumeration_length` gives equality when the list has no duplicates and exactly that membership. These statements concern complete explicit enumerations. They place no storage requirement on a symbolic description, a counting formula, an implicit membership test, or an evaluator that is not required to return such a list.

## 4. The odd squarefree unit theorem

[`squarefree_unit_period`](SquarefreePeriod.lean) assumes

- `m : Nat` with `Squarefree m` and `Odd m`;
- `K : ZMod m` with `IsUnit K`;
- a residue shift `h : ZMod m`.

It proves

\[
\operatorname{SquareTranslationPeriod}(m,K,h)\iff h=0.
\]

Here a period means that acceptance before and after translation agrees **at every coordinate**. For an integer representative $k$ of $K$, the unit condition is equivalent to $\gcd(k,m)=1$. The proof combines the nonzero prime-field cases through CRT and squarefree induction. It covers all odd squarefree moduli, rather than only a supplied finite list.

`squarefree_unit_natural_period_iff_dvd` and `squarefree_unit_integer_period_iff_dvd` give the corresponding statements for all natural inputs and all integer inputs: a shift is a period exactly when it is a multiple of $m$. `squarefree_unit_least_positive_period` proves that $m$ is positive, is itself a period, and is no larger than any other positive period.

The theorem includes $m=1$. Its residue ring has a single element, every integer shift is a multiple of one, and the least positive period is one. This boundary does not assert a nonempty proper subset at modulus one.

The squarefree hypothesis cannot be dropped from the full-period assertion. The [bounded receipt](receipts/bounded-checks.json) verifies that, modulo $9$ with the unit parameter $K=2$, the accepted set is $\{0,3,6\}$ and the least positive period is $3$. With $K=1$, the accepted set is $\{2,7\}$ and the least positive period is $9$. These are direct finite checks, separate from the universal Lean statements.

For nonunit parameters at the supplied squarefree moduli, the checker observes the period $m/\gcd(k,m)$. **This general nonunit formula is not proved by this package.** The universal squarefree theorem above requires a unit parameter; the prime theorem handles its zero-parameter boundary separately.

## 5. What the period theorem says about an evaluator

The result identifies the least period of this exact **modular square-acceptance predicate**. It does not classify the raw sequence $(x^2-4K)\bmod m$, exact squareness over the integers, or a different necessary-condition filter. Those predicates have different meanings and can have different periods. The [Std-only arithmetic guide](../generalized-sieve/README.md#13-arithmetic-restrictions-on-coordinate-and-period-reuse) documents the separate raw-residue and integer-square results.

A full Boolean period does not force every evaluator to scan or store a full period. The proof gives no lower bound on symbolic counting, interval evaluation, preprocessing, arithmetic operations, memory use, or factoring complexity. The explicit-list length theorem applies only when the output is required to enumerate the complete represented set. The cardinality formulas and period classifications establish no new factoring method, faster RSA calculation, or practical crossover.

## 6. Exact interval counts and sharp boundary uncertainty

For a Boolean predicate `test : Nat → Bool`, let $P(n)$ count acceptance in $[0,n)$ and $I(a,b)$ count acceptance in $[a,b)$. If the supplied predicate has period $m$ and $C=P(m)$, [IntervalCounts](IntervalCounts.lean) proves

\[
P(n)=\lfloor n/m\rfloor C+P(n\bmod m).
\]

For natural endpoints $a\le b$, the exact interval identity is

\[
I(a,b)=P(b)-P(a)
=\bigl(\lfloor b/m\rfloor C+P(b\bmod m)\bigr)
-\bigl(\lfloor a/m\rfloor C+P(a\bmod m)\bigr).
\]

The Lean subtraction is natural subtraction; monotonicity makes it exact for ordered endpoints. The quotient/remainder identity also handles Lean's zero-divisor conventions at $m=0$, but gives a useful block decomposition when $m>0$. No period-discovery algorithm or fast boundary evaluator is asserted.

Given only $m$, $C$, and $0\le r\le m$, the universal sharp bounds are

\[
\boxed{\max(0,r-(m-C))\le P(r)\le\min(r,C).}
\]

`prefixCount_bounds` needs no periodicity. `prefixCount_bounds_attained` proves that for every $C\le m$ and $r\le m$, two $m$-periodic Boolean predicates with complete-block count $C$ attain the two endpoints. It does not assert that $m$ is their least period. Neither count-only bound can be improved for arbitrary predicates using those three numbers alone.

`periodTotal_does_not_determine_prefix` and `periodTotal_does_not_determine_interval` formalize the information gap: even at fixed period and endpoints, no function of the complete-period cardinality alone gives the answer for every periodic predicate.

## 7. The incomplete arithmetic quantity

[IncompleteSums](IncompleteSums.lean) uses a supplied finite index set $J$ and coordinate map $x:J\to F$. Distinct indices may map to the same field element; their multiplicity is retained. Define

\[
C_J=\#\{j\in J:x(j)^2-4K\text{ is a square}\},
\quad Z_J=\#\{j\in J:x(j)^2-4K=0\},
\quad S_J=\sum_{j\in J}\chi_F(x(j)^2-4K).
\]

The exact identity is

\[
\boxed{2C_J=|J|+S_J+Z_J.}
\]

Zero is a square but has character zero, making the correction essential. The identity holds in every finite-field characteristic and at $K=0$. `interval_acceptance_balance` specializes it to natural half-open intervals and prime residue coordinates. Repeated periods retain their index multiplicity; reversed endpoints give an empty interval and natural length zero.

The source proves both integer rearrangements,

\[
S_J=2C_J-|J|-Z_J,
\qquad C_J=(|J|+S_J+Z_J)/2.
\]

These are exact algebraic equivalences when size and zero correction are supplied; rewriting the count supplies no faster evaluator. Over the entire field, odd characteristic and $K\ne0$ imply $S_F=-1$ by `complete_quadratic_sum`. That simplification is not an incomplete-interval identity.

The actual quadratic family supplies this counterexample:

| Prime | Parameter | Accepted residues | Complete count | Count in $[0,3)$ |
| --- | ---: | --- | ---: | ---: |
| $7$ | $1$ | $\{1,2,5,6\}$ | $4$ | $2$ |
| $7$ | $2$ | $\{1,3,4,6\}$ | $4$ | $1$ |

`same_prime_total_different_prefix` checks the four counts in Lean. `no_prefix_count_from_total` proves that no function receiving only the full-cycle count returns the length-three prefix count for every parameter modulo seven. The prime and endpoint are fixed. It leaves open evaluators using the actual parameter or richer arithmetic information.

## 8. Exact counting in the adaptive Boolean-oracle model

[OracleCount](OracleCount.lean) defines finite deterministic binary decision trees. Each query reads one coordinate of a supplied Boolean predicate; its answer selects the next subtree. `oracleRun` retains the entire ordered coordinate/answer transcript, including repetitions.

`oracleRun_eq_of_agree` proves that agreement on coordinates visited during the first run preserves its output and entire adaptive transcript. Flipping an absent coordinate leaves that run unchanged, while `oracleCount_flip_ne` proves the required exact count changes.

If a tree is correct for **every** Boolean predicate on a finite domain $\alpha$, `exact_count_queries_all` therefore proves that every coordinate is queried on every input. The terminal theorem gives

\[
\boxed{|\alpha|\le\text{length of that run's query list}.}
\]

This includes the all-false input and empty domain. The model gives no free predicate-dependent advice or preprocessing; such information would require a different hypothesis and cost account. The result is not a lower bound for the restricted quadratic family, symbolic arithmetic evaluators, randomized methods, bit-operation time, memory, or factoring. Its universal quantifier over arbitrary Boolean predicates is essential.

For a structured interval evaluator, the resource ledger remains
$T_{\mathrm{build}}, T_{\mathrm{setup}}, T_{\mathrm{online}}, T_{\mathrm{verify}},
S_{\mathrm{index}}, S_{\mathrm{peak}}$. This package supplies no machine-cost
upper bounds for those entries. A cached full-cycle total also does not
provide the residual boundary data. First-answer costs must include index
construction; amortized claims require an explicit set of queries for which
that same construction can be reused. The separate
[reuse-accounting proofs](../generalized-sieve/README.md#12-first-answer-costs-reuse-and-space)
give the existing declared-cost comparison model.

## 9. Independent bounded validation

[bounded_checks.py](bounded_checks.py) constructs square-residue sets by directly enumerating squares, then constructs the Boolean acceptance tables. It checks every positive shift from one through the modulus against every coordinate. It never stops comparisons after finding a mismatch or a valid period. The [JSON receipt](receipts/bounded-checks.json) records every modulus/parameter case, counts, bounds, excluded ranges, and the checker source hash; the [transcript](receipts/bounded-output.txt) records the result.

The prime checks use all $K=0,\ldots,p-1$ for the supplied primes $3,5,7,11,13,17,19,23,29,31$. The CRT checks use all $K=0,\ldots,m-1$ for $m=15,21,35,33,55,77,105$, with their supplied distinct-prime lists. Two additional cases use $(m,K)=(9,2)$ and $(9,1)$.

| Disjoint input category | Modulus/parameter cases | Positive shifts | Coordinate comparisons |
| --- | ---: | ---: | ---: |
| Prime, nonzero `K` | 148 | 3,196 | 78,788 |
| Prime, zero `K` | 10 | 158 | 3,354 |
| Squarefree CRT, unit `K` | 212 | 13,732 | 1,064,212 |
| Squarefree CRT, nonunit `K` | 129 | 9,227 | 807,769 |
| Prime-power boundary examples | 2 | 18 | 162 |
| **Total** | **501** | **26,331** | **1,954,285** |

All cases passed. The 129 nonunit CRT cases comprise seven zero parameters and 122 nonzero parameters. There are 148 prime cardinality and nonempty/proper checks, ten prime all-accepted checks, and 341 CRT count-product checks. Square-residue construction uses 508 coordinate inputs over 18 distinct moduli. Acceptance-table construction makes 26,331 primary square-membership tests and 5,053 additional component tests for CRT.

Coordinate comparisons reuse Boolean table entries; they are not new square-predicate calls or a bit-operation model. No inputs are skipped inside the declared ranges. Other primes, other composite squarefree moduli, other prime powers of exponent at least two, and other parameters modulo nine are untested here. These checks are independent finite consistency evidence, not substitutes for the universal proofs, timing measurements, or cryptographic-size experiments.

The additional [interval checker](interval_checks.py) uses direct interval enumeration as its reference. Its [receipt](receipts/interval-checks.json) and [transcript](receipts/interval-output.txt) record:

| Check | Exhaustive bounded scope | Comparisons or cases |
| --- | --- | ---: |
| Boolean blocks | Every block of length one through seven | 254 blocks |
| Periodic prefix identity | All endpoints through two block lengths plus one | 3,584 identities |
| Ordered interval identity | All ordered endpoints in those ranges | 27,896 identities |
| Sharp count-only bounds | Every $(m,C,r)$ in those ranges; every intermediate integer attained | 203 triples |
| Single-coordinate flip arithmetic | Every coordinate of every supplied Boolean block | 1,538 flips |
| Incomplete character identity | All parameters at $p=3,5,7,11,13$ and all endpoint pairs $0\le a,b\le2p$, including reversed pairs | 17,623 intervals across 39 parameter cases |
| Complete nonzero character sum | Every nonzero parameter at those five primes | 34 sums |

The universal Lean attainment theorem proves both endpoints of the count bounds; the observation about every intermediate value is bounded check evidence only. The adaptive-tree lower bound is proved in Lean, rather than inferred from finite flips. The actual modulus-seven counterexample is independently checked by direct square enumeration.

## 10. Environment and targeted reproduction

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`](lakefile.toml). The complete transitive dependency revisions are recorded in [lake-manifest.json](lake-manifest.json). All twenty-three local modules use the namespace `QuadraticResidueStructure`.

The [recorded targeted replay](receipts/verification.json) passed the strict warning gate and the axiom audit of all 273 public declarations. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The receipt records exact source hashes, module counts, inventory checks, and bounded, interval, decision, evaluator, implicit, and varying-check results. The [build transcript](receipts/build.txt) and [axiom transcript](receipts/axioms.txt) preserve the corresponding output.

With that toolchain on `PATH`, Python 3.11 or newer, and the pinned dependencies prepared, run from this project directory:

```sh
python3 verify.py
```

The [targeted verifier](verify.py) checks the toolchain and materialized Mathlib revision, inventories all public declarations and private helpers, and runs `lake --wfail build QuadraticResidueStructure`. It generates `Audit.lean` to print every public declaration's axiom dependencies, then runs `bounded_checks.py`, `interval_checks.py`, `decision_checks.py`, `evaluator_checks.py`, `implicit_checks.py`, and `varying_checks.py`, checking source hashes and result status. The source hashes, build result, declaration inventory, and axiom report are recorded separately from the finite checks. Private helpers are checked by the build and audited transitively when referenced by public declarations; separate public axiom records for private helpers are not claimed.

Each of those six Python checkers may also be run independently from this project directory. The shared Std-only RSA project has a separate dependency environment.

## 11. Separate external rate and threshold audits

The [external proof and rate-audit source map](../generalized-sieve/SOURCES.md#completed-explicit-rate-audit) documents `ExternalRateAudit`: **20 theorems and 33 public declarations** making threshold and arithmetic cost-majorant formulas explicit in a separately pinned external proof environment. The completed [threshold-growth audit](../generalized-sieve/ExternalThresholdGrowth.lean) adds **nine theorems** proving a nested-power lower bound on the particular sufficient cutoff and the finite-prefix fallback below it. The two files therefore contain 29 theorems and 42 public declarations, excluded from both this package's 220-theorem inventory and the 337-theorem Std-only inventory.

The growth lower bound concerns a sufficient proof cutoff, not a necessary threshold or actual machine running time. Neither audit establishes a measured runtime, numerical practical crossover, or RSA performance result. No external program implementation is imported into this modular proof package.
