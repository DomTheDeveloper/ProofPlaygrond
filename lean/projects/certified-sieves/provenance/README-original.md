# A Calculus of Certified Arithmetic Sieves

## Release 0.5.0: test the evaluator against the actual counting bottleneck

This project contains executable finite arithmetic sieves, exact polynomial floor-sum evaluators, and Lean proofs connecting their implementations to their specifications. It uses **Lean 4.19.0**, **Std only**, and Python's standard library.

The natural shifted-collision input has coefficient and value content one, full polynomial period modulo an odd denominator, and at least one actual correction row with full period. Its complete correction total is an affine encoding of the original count. This release proves those limitations and distinguishes them from a general summation lower bound. It supplies no new efficient evaluator of the required aggregate.

The complete release has **445 proved theorems in 25 modules**, including **44 additions** to release 0.4.0. **58 theorems are axiom-free**; all others use only the standard logical axioms listed below.

The complete run passes **1,132,843 bounded Python assertions**, **11,596 actual Lean/Python scalar comparisons**, and **503 complete list comparisons**. The list count comprises 204 sieve/prime outputs and 299 normalized coefficient lists. Batch containers and individual coefficients are not counted again. New relevance controls use fixed moduli no larger than 63.

Results, source hashes, theorem dependencies and command receipts are in `verification.json`, `theorems.tsv` and `receipts/`.

### Completed advances

| Direction | Completed result | Boundary |
| --- | --- | --- |
| Exact problem representation | Proved floor representation of the shifted quadratic collision count, including the required constant shift | This is exact semantics, not an efficient aggregate evaluator |
| Normalization applicability | Coefficient content one, and every value-fixed divisor divides one | More general normalization cannot simplify this particular polynomial |
| Genuine period obstruction | Monic quadratics over odd moduli have least period equal to the modulus | The result concerns actual functions, not merely a conservative checker |
| Correction-only obstruction | The quadratic root indicator and its correction have exactly the modulus-multiple periods | This is the zero-index row; other rows can have shorter periods |
| Honest complexity inference | Exact correction/count accounting, plus a full-period sequence with a closed telescoping prefix | A period lower bound is not a universal summation lower bound |

Read **[RSA-RELEVANCE.md](RSA-RELEVANCE.md)** for the current mathematical findings, proofs, cost boundaries and research priorities. [REDUCED-PERIODS.md](REDUCED-PERIODS.md) preserves release 0.4.0's normalization and period interfaces and benchmark interpretation. [BULK-EVALUATION.md](BULK-EVALUATION.md) preserves the preceding bulk-evaluation derivation. [CORE-SIEVES.md](CORE-SIEVES.md) preserves the foundation guide, including all-degree cancellation, interval geometry, information limits and literature attribution. The historical guides identify their original release and benchmark records.

## Reproduce

Install the version in `lean-toolchain`, then run:

```bash
lake build
python3 verify_all.py
lake env lean Demo.lean
lake env lean BulkDemo.lean
lake env lean ReducedDemo.lean
```

For a standalone installation:

```bash
python3 verify_all.py --lean /absolute/path/to/lean --lake /absolute/path/to/lake
```

The verifier builds real imports, regenerates `CertifiedSieves.lean`, compiles it with warnings as errors, requires an axiom audit for every theorem, reruns all finite comparison suites, and records source hashes. Dependencies are limited to the standard axioms `propext`, `Quot.sound`, and `Classical.choice`; unfinished or custom axiom dependencies fail the audit.

The existing synthetic performance experiments are separate from the correctness gate; this relevance audit adds no performance claim:

```bash
python3 python/benchmark_reduced_bulk.py
python3 python/benchmark_bulk_floor.py
```

Benchmarks record source hashes and cost boundaries. They do not use a speed threshold as a correctness test. Preceding-release evidence remains in `receipts/baseline-v0.3-verification.json`, `receipts/baseline-v0.3-bulk-benchmark.json` and `receipts/baseline-v0.4-verification.json`.

## 1. Finite arithmetic sieve core

For supplied candidates and equations \(L_i(z)=R_i(z)\), the compiler constructs modular tests \(L_i(z)\equiv R_i(z)\pmod m\). The actual modular interpreter is proved equal to exact expression evaluation followed by reduction. Every exact solution already in the candidate list survives. Order and repeated list occurrences are preserved; candidate construction and coverage remain explicit inputs.

The shared interface covers composition, refinement, observation fibers, modular consequences, relation certificates, intervals, predicate-call counts and declared expression-operation counts. Equations formed by the certified congruence-preserving derivation rules leave survivor lists unchanged after their premises have been tested.

The circle example \(x^2+y^2=25\), with \(0\le x,y\le12\), retains 169, 59, 9 and 4 candidates after the initial domain and successive moduli 5, 7 and 11. Its survivors are \((0,5),(3,4),(4,3),(5,0)\), with 237 predicate calls. These are finite implementation results.

## 2. Automatic exact normalization

`Normalization` computes the gcd of absolute polynomial coefficients, uses factor 1 for the zero polynomial, divides the coefficients, and checks exact reconstruction. For a nonzero polynomial \(P\), the result \(P=aQ\) has \(a>0\), preserves all integer roots, and gives coefficient gcd one for \(Q\). The automatic constructor is proved successful for every coefficient list. Length and trailing zeros are retained.

The modular precision theorem is inherited:

\[
Q(x)\equiv0\pmod m\iff P(x)\equiv0\pmod{am}.
\]

The normalized same-modulus test refines the original and can be strictly stronger. Cancellation at an unchanged modulus from a congruence alone instead requires an inverse certificate. The automatic normalizer's gcd and reconstruction properties are proved in Lean; Python has independent arithmetic and actual Lean-output comparisons. This procedure does not find roots or factor polynomials.

## 3. Prepared floor sums with a separate period

For signed integer polynomials \(P,E\), fixed positive denominator \(D\), and \(n\ge0\),

\[
F(n)=\sum_{i<n}\left(\left\lfloor\frac{P(i)+E(i)}D\right\rfloor-\left\lfloor\frac{P(i)}D\right\rfloor\right).
\]

Set \(c(i)=P(i)\bmod D-(P(i)+E(i))\bmod D\). Check a positive period \(m\) using divisibility of shifted polynomial coefficients, and check \(A(x+1)-A(x)=aE(x)\), with \(a>0\). Prepare \(T_m(r)=\sum_{i<r}c(i)\) for \(0\le r\le m\). The executable formula is

\[
\boxed{(aD)F(n)=A(n)-A(0)+a\left(\lfloor n/m\rfloor T_m(m)+T_m(n\bmod m)\right).}
\]

`BulkPolynomial.Plan` uses period \(D\). `ReducedBulk.Plan` uses a separately certified \(m\). Both carry the premises of their query theorems. External caches must pass complete recurrence validation. A finite cache does not itself prove global periodicity.

Python proposes a period from the denominator and nonconstant coefficient gcd, then tries a fixed list of small divisors with complete certificate checks. Its result is checked again before acceptance. It does not promise a least period.

The limitation is proved concretely: \(x^3-x\) vanishes modulo 2 on every integer, hence has period 1 as a function, while its shift residual \(3x^2+3x\) fails coefficient divisibility. The checker is sound but incomplete for polynomial functions. Periods of the correction can also be shorter than periods of the individual polynomials.

## 4. Cost and representation guarantees

The reduced builder performs exactly \(m\) declared correction-source evaluations and stores \(m+1\) integers. The formal entry bound is

\[
|T_m(r)|\le r(D-1)\le m(D-1).
\]

These results concern source evaluations, size and magnitudes. They do not count every instruction, coefficient-check operation, allocation or bit operation. Complete recurrence verification traverses the period again; Python also checks types.

Dense-polynomial table construction and recurrence checking use \(O(m(k+1))\) modular Horner steps for maximum degree \(k\), in addition to discovery and coefficient work. Queries still pay for polynomial evaluation and large-integer arithmetic. Ordinary binary encoding gives a table-payload consequence of \(O(m\log(mD+1))\) bits, plus representation overhead; this encoding consequence is not a separate Lean theorem.

The earlier expression-cost interpreter uses a declared arithmetic unit model. Its power operation uses repeated multiplication, so its cost is linear in the numeric exponent. Unit-cost results are not promoted to bit-time results.

## 5. Recorded shorter-period benchmarks

These measurements are retained from release 0.4.0. The implementation files and recorded source hashes are unchanged; no timings were rerun for release 0.5.0.

| Case | Certified period | Full-period first answer | Reduced-period first answer | Observed ratio | Cache entries |
| --- | ---: | ---: | ---: | ---: | ---: |
| Structured input, D=65,536 | 64 | 90.3846 ms | **0.1455 ms** | 621.20x | 65 |
| Unit-leading polynomial x^8, D=8,192 | 1,024 | 19.0374 ms | **2.4433 ms** | 7.79x | 1,025 |
| Structured input, D=2^4096 | 64 | Not run | **0.7222 ms** | — | 65 |

The first two queries have length 1,000,000; the third has length 10^1000+123. These are measured CPython medians for the stated implementations and inputs, not asymptotic bounds.

| Case | Retained plan bytes | Peak traced Python allocations |
| --- | ---: | ---: |
| Structured input, D=65,536 | 3,902 | 5,984 |
| Unit-leading polynomial x^8, D=8,192 | 38,254 | 53,408 |
| Structured input, D=2^4096 | 41,886 | 49,064 |

The 1,000-query structured batch took **0.8522 ms including preparation**, or **0.8522 microseconds per query**. All outputs matched the independent oracle. Full stages, repetitions, memory conditions and source hashes are in `python/reduced-bulk-benchmark.json`.

The first and third cases deliberately use \(D=64K\), \(P=K(x^3+5x)+7\), and \(E=2Kx^2+11\). For \(K>18\), an exact reduction supplies an independent denominator-64 reference. The second case has \(P=x^8\), a unit leading coefficient, and a constant offset; its reduction follows from shifted coefficient identities.

The huge denominator \(2^{4096}\) has **4,097 bits**. Its period is 64, and a query of length \(10^{1000}+123\) returns a positive **2,999-digit** integer. Both actual Lean constructors and the independent Python oracle agree. This deliberately structured case does not imply small preparation for arbitrary denominators. No full enormous-period timing or extrapolation is reported.

First-answer times include fresh proposal, antidifference construction, period/coefficient checks, table construction, complete validation and the first computed integer. Startup, imports, independent verification, decimal rendering, hashing and report writing are excluded. Medians use five fresh preparations; warm timings use 31 calls. Memory comes from separate Python allocation tracing with outputs retained and inputs preexisting; it is not process RSS.

## 6. Exclusion, exact types and implementation evidence

Both evaluators have proved interval queries. Lean takes start and length for \([start,start+count)\); Python takes lower and exclusive upper endpoints. With nonnegative offsets on the interval, a zero query is equivalent to absence of positive floor increments. An additional implication from `Good` to a positive increment gives `Atlas.EmptyFor Good`.

The atlas proves clipping, valid merging, certified unions and covered-domain exclusion. Domain coverage must be supplied. A zero signed sum alone is insufficient: the checked increments 1 and -1 demonstrate the failure.

Review found and fixed a Python issue where numerical equality could admit float cache entries and permit later large-query rounding. Validators now reject float/Boolean coefficients, scales, moduli, periods and cache entries. The original full-period validator received the same fix. Externally constructed records must pass complete validation; query integrality alone is insufficient.

`verification.json` separates bounded Python assertions, actual Lean scalar outputs, and complete lists. Batches and list entries are not counted again. The new comparison suites freshly compile dependencies in isolated directories. Universal results come from Lean proofs; finite comparisons do not prove formal refinement of Python execution.

## 7. Module inventory

| Module | Theorems | Main scope |
| --- | ---: | --- |
| `Algebra` | 30 | Finite filtering, composition and refinement |
| `Information` | 21 | Observation precision, fibers and compatibility |
| `Instances` | 20 | Congruence kernels, discriminants and intervals |
| `Cost` | 11 | Predicate-call costs and redundancy savings |
| `Relations` | 6 | Combination of relation certificates |
| `Bridge` | 3 | Executable sieve equivalence |
| `PrimeSieve` | 4 | Finite prime-generation semantics |
| `Polynomial` | 30 | Expression compiler and modular derivations |
| `Cancellation` | 24 | Signed floor differences and variable-offset cancellation |
| `HigherOrder` | 7 | Constructive all-degree weighted identity |
| `Atlas` | 32 | Discrete interval geometry and exclusion composition |
| `PolynomialCost` | 7 | Declared arithmetic costs of the actual interpreter |
| `Families` | 16 | Concrete equation instances and information limits |
| `IntegerPolynomial` | 17 | Signed coefficient semantics and antidifference checks |
| `ExactTransform` | 15 | Supplied-content transformations and modulus tradeoff |
| `Periodic` | 36 | Periodic sums, cache construction and validation |
| `BulkPolynomial` | 19 | Complete-period plans and queries |
| `BulkBounds` | 8 | Correction and table magnitude bounds |
| `BulkExclusion` | 12 | Prepared interval-zero and covered-domain certificates |
| `Normalization` | 37 | Automatic greatest-content and primitive-quotient proofs |
| `CertifiedPeriod` | 14 | Universal coefficient period certificates and limits |
| `ReducedBulk` | 32 | Shorter-period plans, queries, cache bounds and exclusion |
| `PeriodObstruction` | 16 | Genuine affine/quadratic period necessity and odd monic least periods |
| `RootPeriod` | 16 | Exact periods of the quadratic root indicator and its actual correction |
| `CollisionAccounting` | 12 | Shifted-collision semantics, normalization limits, correction accounting and telescoping control |
| **Total** | **445** | **401 preceding proofs rebuilt; 44 additions** |

The historical source inventory and certificate map do not claim every earlier project or analytic result has been rebuilt. `research-provenance.json` records the attachment, repository snapshot, release history and boundaries. This release does not update the external repository.

## 8. Remaining research obligations

| Component | Status |
| --- | --- |
| Finite sieve algebra, compiler and automatic greatest-content normalization | Kernel-checked executable semantics |
| Exact floor identities, shorter-period certificates, query correctness and cache bounds | Kernel-checked under explicit premises |
| Python period discovery | Every accepted candidate checked; completeness/minimality not claimed |
| Discrete interval exclusion and covered-domain composition | Kernel-checked with sign, detection and coverage premises |
| Complete bit-time/allocation or peak process memory theorem | Not established |
| Continuous logarithmic geometry and useful coverage construction | Separate obligations |
| Full Dedekind/Gauss-sum/conic-count theory and historical C/GMP refinement | Separate obligations |
| Uniform shorter-period assumption for arbitrary inputs | Refuted by the proved odd quadratic and root-correction families |
| Efficient complete shifted-collision aggregate evaluation | Unresolved |
| General summation lower bound inferred from period length | Not supported; the telescoping counterexample disproves that inference |
| General efficient factoring algorithm, new exponent or publication priority | Not established or claimed |

## 9. Paths forward

### A. An evaluation law for the required aggregate

The central unresolved object is the complete count. A new identity must have an independent, efficient construction from its declared inputs. An unknown correction total cannot be supplied as uncharged preparation. A full-period sum does not require an all-prefix cache; focus on the quantity actually needed.

### B. Stop extensions that cannot affect this input

For \(X^2-y^2-2\), coefficient content and value-fixed content are already one. Its modular polynomial period is the full odd modulus, and the actual correction in the zero-index row also has full period. More complete normalization or period certificates may help other families, but cannot remove these proved obstructions. Alternative aggregate identities remain open.

### C. Charge the complete evaluation and coverage cost

Include construction, validation, operand sizes, shared preparation and every required query. For a recursive proposal, prove a decreasing measure and a bound on the full recursion tree. If local exclusion is used, detection implications and complete coverage must accompany local speedups. The new proofs do not establish a lower bound against all possible summation methods or factorization algorithms.
