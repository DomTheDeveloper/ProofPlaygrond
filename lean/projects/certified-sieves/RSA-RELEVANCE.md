# Which arithmetic work addresses the RSA research bottleneck?

## Outcome

The natural shifted-quadratic collision input receives **no normalization or
period reduction from the present evaluator**. This release proves that
limitation for the actual modular functions, and separately for an actual
correction sequence. It also identifies precisely where the unknown count
remains in the prepared representation.

The mathematical objective remains an efficient evaluation law for the
required aggregate from public inputs. Neither these obstruction results nor
the earlier structured-denominator benchmarks provide that law. The results
here narrow the research agenda: additional work on a more complete period
checker or a value-content normalizer cannot resolve this particular input.

Release 0.5.0 adds 44 Lean theorems across `PeriodObstruction`, `RootPeriod`,
and `CollisionAccounting`. The existing arithmetic implementations are
unchanged. The new experimental controls use fixed moduli no larger than 63;
there is no new performance benchmark or cryptographic target computation.

## 1. Specify the quantity whose cost matters

For an odd positive integer \(N\), define

\[
R_N(1)=\#\{(x,y)\in(\mathbb Z/N\mathbb Z)^2:x^2-y^2=1\}.
\]

The attachment identifies efficient exact evaluation of this public count as
an unresolved objective. Its information content is immediate: the invertible
change of variables

\[
u=x-y,\qquad v=x+y
\]

turns the equation into \(uv=1\). Each invertible \(u\) has exactly one inverse
\(v\), so \(R_N(1)=\varphi(N)\). For distinct primes \(N=pq\),

\[
R_N(1)=N-p-q+1.
\]

This establishes what the count contains. It does not provide an inexpensive
method to evaluate it. The bijection above is a mathematical explanation;
this release does not claim a newly kernel-checked finite-cardinality theorem
for it. The formal additions instead address the floor representation and
the proposed compression mechanisms.

## 2. The exact bridge to the existing evaluator

For every integer \(z\) and positive \(N\),

\[
\left\lfloor\frac zN\right\rfloor-
\left\lfloor\frac{z-1}{N}\right\rfloor
=\mathbf1_{N\mid z}.
\]

Consequently the required expression is

\[
R_N(1)=\sum_{y=0}^{N-1}\sum_{x=0}^{N-1}
\left(
\left\lfloor\frac{x^2-y^2-1}{N}\right\rfloor-
\left\lfloor\frac{x^2-y^2-2}{N}\right\rfloor
\right).
\]

For each fixed \(y\), the existing interface must therefore receive

\[
P_y(X)=X^2-y^2-2,\qquad E(X)=1,\qquad D=N.
\]

Its scaled discrete antiderivative is the trivial certificate \(A(X)=X\),
\(a=1\). All summands are nonnegative and belong to \(\{0,1\}\).

The constant **\(-2\)** in the base polynomial matters. Giving the interface
\(P_y=X^2-y^2-1\) with \(E=1\) counts \(x^2-y^2=0\) instead, a different
observable from the same notes.

Formal source: `CollisionAccounting.rowPolynomial_eval` and
`CollisionAccounting.rowFloor_eq_indicator`, using the existing signed
`Cancellation.single_step` theorem.

## 3. Coefficient and value normalization both stop here

The coefficients of \(P_y\) are \([-(y^2+2),0,1]\). The monic coefficient
forces their gcd to be one. A more general normalizer that extracts a divisor
of every integer value also cannot help this polynomial, because

\[
P_y(1)-P_y(0)=1.
\]

Any integer dividing all values must divide that difference. Thus every
positive common value divisor is one. The same argument applies to the root
polynomial \(X^2-y^2-1\).

This closes a specific proposed escape from coefficient normalization; it
does not assert that value divisors are unhelpful in other polynomial families.
For example, the earlier cubic examples remain valid examples of a difference
between coefficient and value divisibility.

Formal source: `rowPolynomial_content_one` and
`rowPolynomial_fixed_divisor` in `CollisionAccounting.lean`.

## 4. The polynomial itself has no shorter modular period

Consider any quadratic \(P(X)=aX^2+bX+c\). If \(m\) is a genuine function
period modulo \(N\), then \(N\) divides \(P(x+m)-P(x)\) for every integer
\(x\). Subtracting the equations at \(x=1\) and \(x=0\) gives

\[
N\mid 2am.
\]

When \(2a\) is invertible modulo \(N\), this forces \(N\mid m\).
In particular, for a monic quadratic and odd \(N\), every positive period
is at least \(N\). Since \(N\) itself is a period of every integer
polynomial modulo \(N\), the least positive period is exactly \(N\).

This is a theorem about the function on **all integer arguments**. It does
not infer nonperiodicity from rejection by an incomplete checker.

For the concrete collision input,

\[
P_y(X+m)-P_y(X)=2mX+m^2.
\]

The current coefficient checker accepts if and only if both coefficients are
divisible by \(N\), which for odd \(N\) is equivalent to \(N\mid m\).
The Python proposer's coefficient-gcd seed is already \(N\), and no proper
positive divisor can be certified. A more complete polynomial-function
certificate cannot produce a smaller period that does not exist.

Formal source: `PeriodObstruction.quadratic_period_requires_divisibility`,
`quadratic_period_multiple_of_modulus`, the checker corollaries, and
`monic_quadratic_odd_modulus_least_period`. The more general inverse theorem
uses an explicit modular inverse witness; the odd monic specialization
constructs a witness directly, without assuming prime factors are available.

## 5. Correction-only periods need a separate argument

Define

\[
I_y(x)=\mathbf1_{x^2-y^2\equiv1\pmod N},\qquad
c_y(x)=P_y(x)\bmod N-(P_y(x)+1)\bmod N.
\]

Euclidean division gives the exact integer identity

\[
\boxed{c_y(x)=N I_y(x)-1.}
\]

For positive \(N\), these two sequences have the same periods. They can
have periods shorter than the polynomial's period: an empty row has constant
indicator zero and constant correction \(-1\). For example, the \(y=1\)
row modulo three is empty.

However, the \(y=0\) row has indicator \(\mathbf1_{x^2\equiv1\pmod N}\).
If \(m\) is a period, shifting the known roots \(1\) and \(-1\) shows
that \(m+1\) and \(m-1\) are roots too. Therefore

\[
N\mid (m+1)^2-(m-1)^2=4m.
\]

For odd \(N\), four is invertible, so \(N\mid m\). Thus this actual
correction sequence has least positive period exactly \(N\). In particular,
no common correction period shorter than \(N\) can serve all rows in this
representation. This does **not** say that every row needs full period.

Formal source: `RootPeriod.correction_period_iff_divides`, whose exact
statement is

```lean
theorem correction_period_iff_divides
    (D m : Nat) (positive : 0 < D) (odd : D % 2 = 1) :
    Periodic.HasPeriod
      (BulkPolynomial.remainderCorrection [-2, 0, 1] [1] D) m
      ↔ D ∣ m
```

The equivalence includes the zero period. The positive-period lower-bound
corollary separately requires \(m>0\). Oddness is indispensable: the root
indicator modulo eight has period two.

## 6. The correction total still contains the original unknown

Let \(k_y=\sum_{x<N}I_y(x)\) and \(C_y=\sum_{x<N}c_y(x)\). Then

\[
\boxed{C_y=N(k_y-1),\qquad k_y=1+C_y/N.}
\]

In particular, **a zero correction total means one collision**, not an empty
row. An empty row has correction total \(-N\). The existing exclusion
theorems correctly apply to the complete nonnegative floor-increment sum;
they must not be applied to the signed correction total alone.

For the aggregate correction \(C=\sum_{y<N}C_y\),

\[
\boxed{C=N(R_N(1)-N),\qquad R_N(1)=N+C/N.}
\]

Supplying this aggregate as a prepared constant supplies an affine encoding
of the original unknown. This observation does not forbid an inexpensive
method to calculate \(C\); it identifies exactly the task that method must
solve. A complete cache certificate also has a cost: the current validator
checks every recurrence and cannot make obtaining the table free.

Formal source: `row_correction_total`, `complete_correction_total`, and
`collision_count_from_correction` in `CollisionAccounting.lean`.

## 7. What the present implementation actually costs on this formulation

The proved builder counts exactly \(m\) source evaluations and stores
\(m+1\) prefix entries. Each collision row forces the current separate
polynomial-period interface to use \(m\ge N\); its least choice is \(N\).
Applying that constructor independently to all \(N\) rows therefore performs
\(N^2\) declared correction-source evaluations, in addition to checking and
arithmetic costs. This describes the current construction, not a lower bound
on every algorithm for the count.

Each requested row endpoint is \(n=N\), exactly one period. The benefit of
amortizing one modest table across an enormous prefix, demonstrated in the
earlier synthetic benchmarks, is absent from that direct application.

Only a complete-period total is needed at this endpoint. Keeping all partial
prefix sums is stronger than the task requires. Streaming each total can
remove the table allocation, but still visits all positions if no additional
summation law is supplied. Reusing rows, exploiting another representation,
or deriving a direct aggregate formula would require a separate argument.

For an input of \(b\) bits, \(N\ge2^{b-1}\). Both a full \(N\)-position
scan and the literal \(N^2\) construction are exponential in \(b\).
A warm query time after such setup does not establish efficient first-answer
evaluation from the public input.

Formal sources: the new period theorems and the existing
`ReducedBulk.prepare_source_evaluations` and `ReducedBulk.prepare_size`.
The multiplication by the number of rows is explicit cost accounting, not a
newly formalized total bit-complexity model.

## 8. Full period does not imply a hard sum

For positive \(N\), consider

\[
f(i)=\left\lfloor\frac{i+1}{N}\right\rfloor-
     \left\lfloor\frac iN\right\rfloor.
\]

Its least positive period is \(N\), yet

\[
\boxed{\sum_{i=0}^{n-1}f(i)=\left\lfloor\frac nN\right\rfloor.}
\]

The sum telescopes and requires one division once \(n,N\) are given.
That is a constant number of arithmetic operations, not constant bit time.
The accompanying correction also has no positive period shorter than \(N\).
Thus period obstructions only defeat the proposed shortening of the explicit
period table; they cannot establish a general summation lower bound.

There is an additional caution specific to the collision problem. Under the
distinct-odd-semiprime promise, the \(y=0\) row has exactly four roots by
the Chinese remainder theorem. Its full-period sum is consequently known
despite its full period. The unresolved quantity is the aggregate across all
rows, rather than the existence of one difficult-looking row.

Formal source: `CollisionAccounting.unitCarry_prefix`,
`unitCarry_period_requires_divisibility`, and
`unitCorrection_period_requires_divisibility`. Existence of period \(N\)
for the linear remainder sequence is immediate from its definition; that
existence is not separately packaged in this module. The four-root observation
is a mathematical explanation, not a new Lean cardinality theorem here.

## 9. Reassess the other proposed cancellation routes under their premises

The supplied research attachment describes several exact identities. Their
computational premises must survive any attempt to compose them:

| Route in the notes | Premise that remains material |
| --- | --- |
| Paired Dedekind values at the factors | Evaluating a public `s(a,N)` does not provide the secret-dependent pair `s(p,q)+s(q,p)` |
| Prime-power modular root counting | The appropriate prime-power structure must be available; an unknown decomposition cannot be charged as free preparation |
| Paired discriminant reflection | Its explicit congruence hypothesis must hold for the actual input |
| Conic, Fourier, or Jacobi aggregate | Cheap individual terms and a correct decoder do not imply a cheap exact aggregate |
| Bounded gap or weighted-region controls | The supplied or searched interval, complete coverage, collision costs and operand sizes remain part of the global claim |

For the attachment's reflection condition
\(2(b^2-4ac)\equiv4a(E+1)\pmod N\), substituting the collision row gives
\(8(y^2+1)\equiv0\pmod N\). For odd \(N\), this requires
\(y^2+1\equiv0\pmod N\), so it is not a generic row identity.
Moreover, \(E=1\) already has only one offset: accelerating a large offset
range cannot address this instance's cost.

These are applicability checks against the supplied notes, not a new audit
of every historical implementation or a claim of novelty.

## 10. Paths forward

The highest-value mathematical target is a law for the **needed aggregate**,
with a proved construction cost. A proposal should state its exact output,
every auxiliary input, the complete cost of constructing those inputs, and
the proof that its result equals the target. If the method recurses, it needs
a decreasing measure and a bound on the full recursion tree. If it uses
prepared data, that data needs an independent construction and validation
bound. The present unknown total cannot appear as an uncharged boundary term.

| Research choice | Decision for this input | What would change the decision |
| --- | --- | --- |
| More coefficient normalization | Resolved: content is one | A materially different expression with useful exact content |
| Value-only fixed-divisor normalization | Resolved: values at zero and one already force content one | A different representation, with its construction cost proved |
| A more complete polynomial-period checker | Cannot shorten these monic quadratics over odd moduli | A different summation mechanism |
| One shorter correction period shared by every row | Ruled out by the actual zero-index row | A method that does not require this common period |
| Store only endpoint totals | Potential memory simplification | A new evaluation law is still needed for time improvement |
| Direct complete-sum or aggregate identities | The central unresolved mathematical question | Exactness plus a total complexity bound from public inputs |
| Broader local exclusion claims | Conditional on detection and full-domain coverage | A complete costed coverage argument |

The existing proof package can check algebra, interfaces, and exclusions once
a candidate aggregate law exists. Expanding its generic theorem inventory
without addressing an identified obligation should not be counted as progress
on the evaluator bottleneck.

## Verification and provenance

The complete release is recorded in `verification.json`; individual axiom
dependencies are in `theorems.tsv`. New bounded controls and fresh Lean-output
comparisons are recorded in `python/relevance-checks.json`. That suite passes
40,112 Python assertions and 707 actual Lean scalar comparisons, with no
additional count for the eight output batches. All eleven transitive source
modules for those comparisons are freshly compiled into an isolated path.

The controls include odd composites, prime powers, the boundary modulus one,
even-modulus counterexamples, empty rows, signed floor arguments, and the
full-period telescoping example. The Python public period checker rejects
period zero; Lean's raw algebraic checker permits it. The suite explicitly
preserves that interface distinction.

Source attachment: `Pasted markdown(5).md`, SHA-256
`4f5da5dd5c3749e00effb25530e940e01a7a0ca503c041b96fdb865339c12c86`.
The audit uses its Parts I–IV and later coverage discussion. Historical
benchmarks and repository publications remain historical claims; this release
does not re-run them. Earlier release verification is preserved under
`receipts/baseline-v0.4-verification.json`.
