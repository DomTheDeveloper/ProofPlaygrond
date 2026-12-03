# Combined graph complexity: scoped bounds and open questions

**Audit correction, 2 December 2026, by Dom the Developer.** The universal
combination theorem, universal information bounds, and global impossibility
conclusions in the earlier version were not proved and are withdrawn. They must not be cited as
theorems. Upper bounds for selected procedures do not establish matching lower
bounds for every representation or shared computation. See the
[frontier audit](../../../lean/FRONTIER-AUDIT.md) for the corrected comparison.

The midpoint residue condition is that `a² − N` is a square modulo the chosen
modulus, including zero; the original `a² ≡ N` condition was incorrect.
For a prime modulus not dividing N, admissible factor residues in the local
product equation are the nonzero residues, not every residue. Finite projection
ambiguity does not prove an information or computational lower bound for the
full input N. The earlier text remains available in Git history.

## Interval-search comparison

Classical product and multipoint techniques provide square-root-type upper
bounds in interval width W, with bit-arithmetic and logarithmic factors.
[Peng et al. (2018)](https://doi.org/10.1007/978-3-319-93638-3_1) give direct prior art.
Applying this procedure over width sqrt(N) gives a fourth-root-type upper bound.
Summing its upper bounds on geometrically shrinking widths preserves that order.
This calculation is not a matching lower bound for all interval procedures or
all Hilo comparators. The cost of answering each query must be included.
A product gcd equal to N may also require refinement to extract a proper divisor.

## Preserved interval-cost calculation

The geometric-sum calculation from the earlier draft is a conditional upper
bound for the specified interval procedure. If each width-W query costs at most
A sqrt(W) L for W <= D, with L accounting for shared arithmetic and logarithmic
overhead, successive half-width queries satisfy

\[
T(D) \le AL\sum_{i=0}^{\infty}\sqrt{D/2^{i+1}}
     = \frac{AL\sqrt D}{\sqrt 2-1}.
\]

For D = floor(sqrt(N)), this is at most AL N^(1/4)/(sqrt(2)-1).
This calculation does not establish a matching lower bound, universal
optimality, or impossibility for other algorithms. Any refinement needed
after a product gcd equal to N must also be charged.

## Combination and representation statements

A fixed finite portfolio may inherit an upper bound comparable to its best
applicable member, with scheduling and overhead charged. An algorithm that
shares constraints is a different construction. No equality asserting that all
such combinations have exactly the best individual exponent has been proved.

Distinct explicit states do not exclude compressed representations. A barrier
for a family applies to all machines only after proving that the family covers
all correct machines. The master project's better.lean states this obligation.
The equivalence of exact factor-sum recovery and factoring supplies no universal
O(1)-information bound. Even a proved o(b) bound would not imply O(1).

## Comparison targets and open work

Standard GNFS has a conventional heuristic L constant about 1.923; Coppersmith's
multiple-field variant has theoretical heuristic constant about 1.901883.
See [Coppersmith (1993)](https://doi.org/10.1007/BF00198464). These expressions
are not calibrated finite-input runtime forecasts. Recent deterministic
formalizations and manuscripts must be considered before calling N^(1/5)
the latest bound; the frontier audit records that distinction.

No general-RSA NFS improvement or universal impossibility follows from the
current graph results. A new construction must connect public-input setup,
complete coverage, output extraction, and total cost. ContractionCover.lean
supplies a numerical tradeoff in its stated support model, not a lower bound
on arbitrary factoring algorithms.
