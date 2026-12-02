# Quadratic residue counts and exact Boolean periods

This separate Mathlib project contains **48 completed public theorems in five modules**, with **56 public named declarations** and **four private helpers**. It formalizes classical finite-field counting, translation symmetry, and the Chinese remainder theorem (CRT) for the predicate

\[
A_m(K)=\{x\in\mathbb Z/m\mathbb Z:\exists y,\ y^2=x^2-4K\}.
\]

Zero is included as a square. The main period theorem says that, for an **odd squarefree modulus** and a **unit parameter** `K`, the least positive period of this Boolean acceptance predicate is exactly the modulus. The prime-field count is exactly $(p+\chi_p(K))/2$ when $K\ne0$. These are proofs about a specified modular predicate; they supply no new factoring algorithm or practical RSA performance claim.

[Prime-field proofs](PrimeField.lean) · [Prime translation proofs](TranslationStabilizer.lean) · [CRT proofs](CRTCount.lean) · [Squarefree period theorem](SquarefreePeriod.lean) · [Integrated count theorem](QuadraticResidueStructure.lean) · [Bounded checks](receipts/bounded-checks.json) · [Checker transcript](receipts/bounded-output.txt)

[Verified source hashes and declaration inventory](receipts/verification.json) · [Complete public-declaration axiom report](receipts/axioms.txt) · [Generated audit](Audit.lean)

## Package and proof scope

| Module | Public theorems | Public declarations | Completed results |
| --- | ---: | ---: | --- |
| [PrimeField](PrimeField.lean) | 12 | 15 | Exact square-acceptance cardinality in every finite field of characteristic different from two; prime specialization, nonempty/proper bounds, and the zero-parameter boundary. |
| [TranslationStabilizer](TranslationStabilizer.lean) | 11 | 13 | Nonzero translation invariance forces a function on a prime residue field to be constant. Natural and integer periods of a nonconstant function are exactly the multiples of the prime. |
| [CRTCount](CRTCount.lean) | 17 | 20 | Exact product cardinalities, componentwise translation invariance, modular square acceptance under CRT, and lengths of complete explicit enumeration lists. |
| [SquarefreePeriod](SquarefreePeriod.lean) | 6 | 6 | Exact prime-parameter classification and the full-period theorem for every odd squarefree modulus with a unit parameter, including natural, integer, and least-positive formulations. |
| [QuadraticResidueStructure](QuadraticResidueStructure.lean) | 2 | 2 | Identification of the prime-field and residue-ring sets; exact two-prime character count. |
| **Total** | **48** | **56** | Four private helpers occur in `PrimeField`; they are excluded from both public columns. |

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

## 6. Independent bounded validation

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

## 7. Environment and targeted reproduction

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`](lakefile.toml). The complete transitive dependency revisions are recorded in [lake-manifest.json](lake-manifest.json). All five local modules use the namespace `QuadraticResidueStructure`.

The [recorded targeted replay](receipts/verification.json) passed the strict warning gate and the axiom audit of all 56 public declarations. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The receipt records the exact source hashes, module counts, inventory checks, and bounded-check result. The [build transcript](receipts/build.txt) and [axiom transcript](receipts/axioms.txt) preserve the corresponding output.

With that toolchain on `PATH`, Python 3.11 or newer, and the pinned dependencies prepared, run from this project directory:

```sh
python3 verify.py
```

The [targeted verifier](verify.py) checks the toolchain and materialized Mathlib revision, inventories all public declarations and private helpers, and runs `lake --wfail build QuadraticResidueStructure`. It generates `Audit.lean` to print the axiom dependencies of every public declaration, then reruns `bounded_checks.py`. The source hashes, build result, declaration inventory, and axiom report are recorded separately from the bounded mathematical checks. Private helpers are checked by the build and audited transitively when referenced by public declarations; a separate public axiom record for each private helper is not claimed.

For only the independent finite checks, run `python3 bounded_checks.py`. Use this independent project directory for either replay; the shared Std-only RSA project has a separate dependency environment.

## 8. Separate external rate audit

The [external proof and rate-audit source map](../generalized-sieve/SOURCES.md#completed-explicit-rate-audit) documents `ExternalRateAudit`: **20 theorems and 33 public declarations** making threshold and arithmetic cost-majorant formulas explicit in a separately pinned external proof environment. Those declarations are outside both this package's 48-theorem inventory and the 337-theorem Std-only inventory. The rate audit's arithmetic upper bounds and supplied compilation constants establish no measured runtime, numerical practical crossover, or RSA performance result. No external program implementation is imported into this modular proof package.
