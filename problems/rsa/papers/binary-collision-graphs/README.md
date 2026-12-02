# **Exact Binary Collision Graphs**

By **Dom the Developer**.

This iteration studies a concrete modulus-only construction for the bounded predicate

    x < N and y < N and x² − y² = 1 (mod N).

It splits the input bits, merges semantically identical continuation functions, and counts satisfying assignments in a layered directed acyclic graph. Construction uses N and a declared variable order. It does not receive a factorization, a totient, or the expected count.

The supplied program is a fixed small mathematical experiment. It does not perform factor recovery or cryptographic-size evaluation. Its exhaustive truth construction is charged explicitly; a compact final graph does not establish efficient construction.

## Deliverables

- `paper.pdf`: paper with the full elementary proofs, experiment, costs, and formalization limits.
- `paper.tex`: editable paper source; the bundle includes its figure dependency.
- `lean/BinarySplit.lean`: 24 new Lean theorems, with both unchanged dependency modules included.
- `lean/binary-verification.json`: fresh compiler audit and executable comparison receipt.
- `experiment/diagram-results.json`: complete fixed experiment, including every layer width and stage cost.
- `figures/layer-widths-253.pdf` and `.png`: scientific figure drawn from the saved results.
- `verification/`: separate review, document checks, and release integrity checks.
- `SHA256SUMS`: integrity manifest for the release files.

The sole public byline is **Dom the Developer**. Dated December 2, 2026.

## Completed results

All 128 odd moduli from 1 through 255 were evaluated under six fixed bit orders,
giving 768 correctly reconstructed diagrams. An independently built square
histogram confirmed every count. No factors, supplied count, or totient enter
graph construction or counting. Prime labels are generated only afterward for
46 distinct-prime semiprime checks.

| Order | Median states on 46 semiprimes | Tied smallest on those inputs |
|---|---:|---:|
| x then y | 205.5 | 37 |
| y then x | 218 | 12 |
| Interleaved LSB | 367 | 0 |
| Interleaved MSB | 372 | 0 |
| Middle-out | 370 | 0 |
| Outside-in | 391.5 | 0 |

The blocked orders tie on three inputs. Every tested interleaving is larger than
the best blocked order on every semiprime in this finite dataset. This does not
establish an optimal order among all possibilities or predict larger inputs.

For N=253, all orders count 220 solutions. The x-then-y graph has 306 states and
608 transition edges, while the four interleaved graphs have 653 to 680 states.
Every graph was nevertheless compiled from 65,536 padded truth positions.
The literal construction requires 4^b positions for b bits per coordinate;
compilation visits 4^b-1 child pairs per order. It does not improve the prior
O(N) arithmetic-operation histogram evaluator.

The Lean receipt contains 24 new audited theorems, 52 unchanged dependency
theorems, and 3,440 comparisons of actual Lean scalar outputs against independent
integer reference calculations. There are 592 distinct collision inputs, plus
the declared auxiliary parity and rectangle families. Scalar comparisons are
not independent mathematical samples. The actual uncompressed recursion is
proved to visit exactly 4^b leaves.

## Mathematical scope

Every bounded rectangle admits an exact parity split into four smaller rectangles, with separate even and odd side lengths. Quadratic congruences remain quadratic after substitution. This establishes closure of the state description, but does not bound the number of distinct states by a polynomial in input bit length.

At N=253, after seven low-bit splits per coordinate, the proved injectivity
statement gives 16,384 distinct normalized literal coefficient tuples. The
saved LSB-order graph has only five residual Boolean functions at layer 14.
This is derived from the theorem and existing record, not a new experiment.
It illustrates the gap between literal coefficient matching and semantic
merging: different formulas can represent the same function on the few
remaining assignments. Efficiently discovering these classes without first
enumerating their prefixes remains the construction problem.

The graph experiment uses one state for each distinct continuation function at each layer. Two nodes merge only when their ordered child pairs agree. Equal-child nodes remain present, so the two assignments to their bit are both counted. This is a canonical layered diagram for the chosen order, not a fully reduced ordered binary decision diagram with skipped variables.

For a distinct odd semiprime, the matrix of the square-difference predicate has an exact row-support rank. The resulting state lower bound applies at the cut after all bits of one coordinate have been read. It does not apply to every variable order or every possible exact counting algorithm.

## Cost interpretation

Truth construction, graph construction, weighted evaluation, independent verification, retained index size, and peak allocations are distinct costs. Any first-answer figure must include truth and graph construction. Reuse refers to the same compiled modulus/predicate/order; it does not give new moduli free preprocessing.

The experiment compares six fixed variable orders on small odd moduli. Those are multiple representations of the same underlying predicate, not independent mathematical inputs. Any order preference reported from this range is an observation, not an asymptotic theorem.

At N=253 with x then y, the recorded first answer charges 0.017136 ms setup,
21.161482 ms truth construction plus rearrangement and compilation, and
0.013770 ms graph evaluation, for 21.192388 ms total. Full-function and independent
count verification add 0.105700 ms, giving 21.298088 ms for the first validated
answer. These are one correctness run's descriptive timings. They are not a
repeated speed benchmark. The separate peak-memory probe at N=255 reports
973,938 traced Python bytes, not process RSS or a global bound.

For q repeated graph evaluations of the same compiled N, predicate, and order,
the average includes `(T_setup + T_build)/q + T_online`. If verification is
performed on every evaluation, add its cost each time. This does not amortize
construction across different moduli. For an identical scalar query, caching
the scalar itself would avoid repeated graph evaluation.

## Reproduce

The diagram experiment uses Python 3.10 or newer and its standard library:

```bash
python3 experiment/diagram_experiment.py
```

The Lean verifier requires Lean 4.19.0 with Std and accepts only a compiler path:

```bash
python3 lean/compare_binary.py --lean /absolute/path/to/lean-4.19.0/bin/lean
```

These fixed runs overwrite timestamped measurement receipts. They freshly
compile and evaluate the declared small inputs; no arbitrary target or recovery
interface is supplied. To redraw the scientific figure from saved results,
install matplotlib and run `python3 figures/make_figure.py`. To compile the paper
in a standard TeX installation, run `pdflatex paper.tex` twice
from this directory. Keep the included `figures/` directory beside the TeX file.

## Provenance

The splitting and graph-merging framework is standard Boolean-function mathematics. See Randal E. Bryant, *Graph-Based Algorithms for Boolean Function Manipulation*, IEEE Transactions on Computers 35(8), 677–691 (1986), DOI 10.1109/TC.1986.1676819, and his chapter *Binary Decision Diagrams: An Algorithmic Basis for Symbolic Model Checking*. This package makes no novelty claim for decision diagrams or Shannon decomposition.

The accompanying formal proof and numerical records state their exact scopes. The remaining research obligation is efficient construction and evaluation with a proved bound on intermediate state growth; finite correctness alone does not establish that bound.

## Subsequent work

[Beyond the Truth Table](../sparse-collision-graphs/) supplies a sparse constructor
that avoids the full truth vector, together with a separate classical quotient
aggregation route for the scalar count. This paper and its retained experiment
are preserved as the original dense-construction baseline.

## Paths forward

1. Prove a structural construction that avoids generating the full truth vector.
   Its intermediate work and storage must be bounded, including any equality
   tests used to merge states.
2. Find provable semantic equivalences beyond identical normalized quadratic
   coefficients. The latter remain distinct for every pair of low-bit prefixes
   while 2^r <= N; literal coefficient matching alone cannot merge them.
3. Prefer an exact aggregate representation when retaining the entire Boolean
   function is unnecessarily expensive. The row-support theorem bounds the
   blocked diagram model, not every method for computing a scalar count.
4. Before any scale claim, prove correctness and growth bounds, compare total
   first-answer cost with the existing O(N) arithmetic-operation reference,
   and account for peak allocations and stored data.
