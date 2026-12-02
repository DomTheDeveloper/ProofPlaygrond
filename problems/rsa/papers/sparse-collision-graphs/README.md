# **Beyond the Truth Table**

## Sparse Collision Graphs and Exact Quotient Aggregation

**Dom the Developer**

This release provides two exact constructions for the collision count

\[
R_N(1)=\#\{(x,y):0\le x,y<N,\ x^2-y^2\equiv1\pmod N\},
\]

with odd positive `N`. A sparse graph constructor builds the accepted Boolean function without allocating its dense padded truth table. A separate scalar evaluator uses the classical summatory-totient recurrence to obtain the count without constructing that graph or enumerating its accepted assignments.

The retained scalar run verified **140/140 fixed inputs** against an independent histogram. Its fully charged first answer was faster than that histogram in **15/140 observations**. The graph run verified **822 order instances** on 137 moduli, including agreement with all **768 historical overlap instances**. Two independent Lean modules contribute **40 new theorem declarations: 24 for sparse weighted tries and 16 for generic quotient grouping**.

The totient recurrence is classical. This release makes no novelty claim for it, no general factoring-speed claim, and no cryptographic-size success claim. The largest graph input is 16 bits and the largest scalar input is 24 bits.

The [PDF paper](paper.pdf) and [LaTeX source](paper.tex) develop the mathematical arguments. Detailed evidence is in the [graph README](experiment/README.md), [scalar README](scalar/README.md), [sparse Lean README](lean/README.md), and [quotient Lean README](lean/QuotientBlocks-README.md). The [earlier binary collision graphs](../binary-collision-graphs/) provide the companion construction and its limitations.

## What changed

### Sparse graphs

For odd `N > 1`, the constructor scans every candidate `u` and retains it when its modular inverse `v` exists. The invertible substitution

\[
x=(u+v)/2,\qquad y=(v-u)/2\pmod N
\]

enumerates exactly the accepted assignments. `N = 1` supplies `(0,0)` explicitly. Construction receives `N` alone, with no factors, prior count, or decomposition.

Each assignment is encoded in one of six fixed bit orders. Layer maps retain present prefixes, represent missing children by zero residuals, and merge equal ordered child pairs within each layer. Both branches contribute even when their child IDs agree. Complete accepted-path reconstruction, decoding, uniqueness checks, and the independent histogram validate the declared cases.

For `N = 253`, x then y requires **1,654 parent-pair visits**, compared with **65,535** in the dense constructor, while retaining the same **306 states**. At `N = 64,507`, that order has **75,601 states**; its padded truth space contains **4,294,967,296 positions**, which the sparse constructor does not allocate. The method still scans `N` inverse candidates and stores accepted words and prefixes. For `r` accepted words of total width `d`, this nonempty collision set has at most `1 + d*r` present prefix entries.

The graph suite contains 137 moduli under six orders. Its **822 order instances are not 822 independent moduli**. All **768 overlap instances** reproduce the earlier complete width vectors and structural statistics. A separate paired check reuses four moduli and 24 orders; sparse first-answer time was lower in all 24 observations. This is one paired pass, not a statistical benchmark or a universal ordering theorem.

### Scalar quotient aggregation

For odd `N`, the substitution also gives `R_N(1) = phi(N)`, with `phi(1) = 1`. Set `S(0) = 0` and `S(n) = sum(phi(j), j=1..n)`. The classical divisor identity yields

\[
S(n)=\frac{n(n+1)}2-\sum_{k=2}^{n}S(\lfloor n/k\rfloor),
\qquad R_N(1)=S(N)-S(N-1).
\]

At a current index `l`, the implementation groups equal quotients using `q = n // l` and `r = n // q`, subtracts `(r-l+1)*S(q)`, and continues at `r+1`. A fresh divisor-subtraction base supplies `S` through

\[
B=\min\left(N,2^{\lceil2\,\mathrm{bit\_length}(N)/3\rceil}\right).
\]

**Separate cache arrays anchored at `N` and `N-1`** share only the universal base prefix table. Each large quotient `q` uses index `root // q`; bounds and `root // (root // q) == q` are asserted inside the measured recurrence. Quotient closure and self-duality justify this mathematical index map. Cached summatory values are positive, so zero is an unfilled sentinel. At `N = 1`, the base returns `S(1)-S(0)=1`.

## Retained scalar results

The 140 odd inputs include all 137 graph moduli and three further values through 16,777,207. Every independent histogram completed within the payload budget and below the periodically checked time threshold. No incomplete reference was marked verified.

Times are milliseconds from **one retained run**. First-answer time includes the fresh base and both caches. Core payload comprises retained base-prefix and value-cache arrays; diagnostic arrays are additional.

| N | B | Exact count | First answer (ms) | Histogram (ms) | Core payload (bytes) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0.018618 | 0.182255 | 32 |
| 253 | 64 | 220 | 0.048724 | 0.032319 | 584 |
| 64,507 | 2,048 | 64,000 | 4.280162 | 14.860613 | 16,904 |
| 99,991 | 4,096 | 99,990 | 6.821073 | 20.970024 | 33,176 |
| 1,022,117 | 16,384 | 1,020,096 | 31.186685 | 332.198293 | 132,088 |
| 16,777,207 | 65,536 | 16,769,016 | 235.587736 | 8,263.203637 | 528,392 |

All **140/140 counts agree** with the N-only square-residue histogram and cyclic correlation. The scalar was faster on **15/140 first answers**. Small-input overhead and process state matter; the selected rows are not an average or a statistical performance claim. Historical graph timings concern a different output and a different retained run.

## Fully charged costs and storage

The scalar first-answer cost includes threshold selection, the entire divisor base, both cache allocations, both fresh root queries, and the final subtraction. The first validated answer additionally charges the independent histogram and comparison. For the largest input these totals are **0.235587736 seconds** and **8.498794217 seconds**, respectively. One warm reuse is explicitly separate; amortization projections apply only to the same retained caches. A new `N` pays for a fresh base and both caches. Physical case wall time also includes diagnostics and the warm query.

Across the main scalar suite, base construction performs **902,313 divisor subtractions** and **97,516 prefix additions**. Cold queries perform **597,507 quotient-group visits**, **597,787 recursive calls**, and **3,936 checked cache-index accesses**, storing **1,452 memoized values**. Their grouped intervals account for **216,776,277 original summation terms**; that is a represented cardinality, not performed termwise evaluation. The histogram separately performs **18,044,792 source visits and the same number of correlation products**.

The arrays use 64-bit unsigned elements because all summatory values in this fixed suite fit. For `L_a = a // (B+1) + 1`, retained core payload is `8*(B+1+L_N+L_(N-1))` bytes. Diagnostic arrays add `8*(L_N+L_(N-1))` bytes. Base construction temporarily holds two arrays of `B+1` elements. Payload figures exclude object headers, metadata, recursion frames, and other interpreter allocations.

| Largest scalar input: storage measure | Bytes |
|---|---:|
| Retained core payload | 528,392 |
| Additional diagnostic arrays | 4,096 |
| Two base-array payloads during construction | 1,048,592 |
| Peak traced Python allocations in the separate scalar probe | 1,058,892 |
| Independent histogram payload | 67,108,828 |

The scalar allocation probe includes fresh base construction, both caches, cold queries, and comparison. It excludes histogram allocation and reports Python-traced allocations, not RSS or native totals. The separate graph probe at `N = 64,507`, middle-out order, reports **52,620,944 peak traced Python bytes**, including graph construction and accepted-path validation. These probes measure different tasks and are not a matched memory benchmark.

Graph first-answer time charges order setup, inverse enumeration, word encoding, sparse compilation, and weighted counting. Its validated time adds pair checks, complete accepted-path reconstruction and decoding, histogram work, and comparisons. Physically shared per-modulus work is still charged once to each hypothetical first answer. Graph construction and validation remain much more expensive than the histogram scalar in the retained examples.

The histogram has a **128 MiB payload budget** and a **60-second threshold checked periodically**; the largest retained reference took about 8.263 seconds. Whole-suite timings and tracing overhead are separately recorded. Nested stages must not be added as independent totals.

The paper supplies the elementary scalar bounds `O(B log B + N/sqrt(B))` logical operations and `O(B + N/B + log N)` integer cells. The fixed threshold gives **`O(N^(2/3) log N)` logical operations and `O(N^(2/3))` cells**. This is mathematical analysis, not a Lean-certified end-to-end complexity theorem. Division, multiplication, indexing, and function evaluation are not constant-time on arbitrary-size integers. The dependence remains exponential in input bit length, and the fixed-width implementation is not an arbitrary-size integer implementation.

## What Lean certifies

Both modules compile freshly in Lean 4.19.0 with warnings treated as errors, import only `Std`, and audit every theorem declaration. Axiom dependencies are limited to standard `propext` and `Quot.sound`.

For the trie statement, `k` is input-list length including duplicates, `d` is the selected bit width, and `J` is the number of actual nonempty branch nodes.

| Module | New declarations | Certified scope | Fixed executable checks |
|---|---:|---|---|
| `SparsePrefix.lean` | 24 | Actual weighted-list sparse trie; exact prefix sums, duplicate multiplicity and both branches; exactly `k*d` bit classifications, `k` terminal additions and `2*J+1` calls; actual nonempty-node bound `sum(i=0..d) min(2^i,k)` | 70 lists, 1,165 occurrences, 10,738 prefix queries; **33,840 correlated result scalars** |
| `QuotientBlocks.lean` | 16 | Actual generic grouped sum; sufficient fuel; complete ordered block partition; endpoint arithmetic and counters; floor nesting, positive-quotient self-duality and mathematical index injectivity | 6,630 sums, 17,502 block records, 2,080 legal-start cases, 5,265 nesting cases; **143,978 correlated result scalars** |

The **40 declarations include supporting lemmas**, not 40 independent discoveries. The two comparison totals belong to separate fixed verification suites and are not independent experimental samples.

The sparse proof uses list multiplicity, retains zero-weight entries, and certifies its Lean trie rather than Python hash-consing. The quotient proof certifies the grouping transformation for arbitrary `Nat → Nat` functions rather than the number-theoretic totient identity. Neither module proves the separate Python cache implementation, the complete totient program, or the paper's total-cost analysis. Separate receipts record these boundaries.

## Reproduction and evidence

From this package directory, the fixed experiments accept no arguments or arbitrary targets:

```bash
python3 experiment/sparse_diagram_experiment.py
python3 scalar/scalar_experiment.py
```

With Lean 4.19.0 available:

```bash
python3 lean/verify_sparse.py --lean /absolute/path/to/lean
python3 lean/verify_quotient.py --lean /absolute/path/to/lean
```

Compile `paper.tex` twice with pdfLaTeX from this directory; standard AMS, booktabs, graphicx, and hyperref packages are required. This paper has no external figure dependency.

The Lean verifiers compile into fresh isolated import directories; no checked-in `.olean` is required. A rerun changes timing and timestamp fields. All observations here refer to the retained files.

- [Graph results](experiment/sparse-diagram-results.json) contain every order, width vector, work counter, validation stage, and index metric.
- [Scalar results](scalar/scalar-results.json) contain all 140 inputs, every stored large quotient, root-specific counters, first-answer and warm timings, reference budgets, payloads, and allocation measurements.
- [Sparse receipt](lean/sparse-verification.json) and [actual values](lean/sparse-values.json) preserve its independently compiled checks.
- [Quotient receipt](lean/quotient-verification.json) and [actual values](lean/quotient-values.json) preserve the new checks and verify that the earlier sparse artifacts remained unchanged.
- Each formal package includes its theorem/axiom audit and source hashes. The graph package also includes unchanged dense reference source and results, checked against their original hashes.

## Paths forward

- Seek an exact scalar representation that reduces both the `N^(2/3)`-scale base and quotient-state work; charge complete construction and query costs.
- Extend the formal chain through the divisor identity, scalar recurrence, and actual cache representation, preserving an explicit arithmetic and storage model.
- Use the frozen scalar and graph results to evaluate aggregation identities, rejecting apparent gains that hide enumeration, precomputation, or first-answer costs.
