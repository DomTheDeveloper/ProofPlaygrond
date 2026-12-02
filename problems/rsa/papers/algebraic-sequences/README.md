# Algebraic Sequences for Prime Products

## Exact Compression and the Cost of Construction

By **Dom the Developer** · December 2, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Markdown](paper.md) · [Lean core](../../lean/projects/algebraic-sequences/) · [Exact checks](../../code/algebraic-sequences/) · [Recorded evidence](../../artifacts/algebraic-sequences/)

The paper proves an exact factor-selector sequence, its run-length compression, an eventually correct rational-polynomial family, a nested interpolation recurrence, finite-catalogue degree bounds, and the impossibility of a fixed nonzero polynomial relation selecting a factor across the unbounded distinct-prime domain.

**Existence and compression are proved. A fast general construction from the product is not proved.** The explicit run-length constructor is equivalent to factoring with polynomial overhead. The polynomial family is generated from labelled prime-product catalogues, whose full construction cost must be included.

## Complete claims

| Result | Scope |
| --- | --- |
| Exact cutoff | The divisor-coefficient prefix product is one before the smaller factor and zero thereafter. |
| Exact compression | The sequence is a run of q-1 ones followed by zeros; its generating polynomial is a finite geometric sum. |
| Encoding equivalence | Computing the explicit run length from N is equivalent to computing the factors, with polynomial overhead. |
| Polynomial sequence | Rational interpolants eventually return the smaller factor at every fixed semiprime input. |
| Fixed-relation theorem | A single fixed nonzero bivariate polynomial cannot contain every factor-selector pair; this is not an algorithmic lower bound. |
| Literal cost | The displayed full scan has an exponential number of iterations in the input bit length. |

All claims are stated with complete written proofs in the paper. The [original detailed proof notes](../../artifacts/algebraic-sequences/round15/proofs/) retain the fuller representation-model discussion.

## Graph-to-graph continuation

The [complete transport proofs](../../artifacts/algebraic-sequences/round16/proofs/graph_transport.txt) establish:

- Unlabelled two-word live topology is classified by word length and the first/last differing positions.
- One shared positionwise XOR relabelling transports both swapped operand paths exactly when the operand XORs agree.
- A route-respecting structural map allowing edge relabelling exists exactly when the target branch interval is contained in the source interval.
- An exact width-two bridge exists over paired input/output symbols. Determinism on paired symbols is distinguished from determinism on input bits alone.
- Zero-delay left-to-right transport of supplied words exists exactly when the target first difference is no earlier than the source first difference. The right-to-left condition is the corresponding last-difference inequality.
- Generating-polynomial differences are signed shifted geometric segments, with exact telescoping composition.

These transfer constructions use supplied words, masks, or operand changes. The cost of obtaining those data from products is explicitly charged; the transport laws do not supply an inexpensive N-only selector.

## A graph feature calculated directly from N

The follow-up [product-residue proof](../../artifacts/algebraic-sequences/round16/proofs/product_join.txt) establishes, for arbitrary odd positive operands,

$$
(p\mathbin{\mathrm{XOR}}q)\bmod8=(pq-1)\bmod8.
$$

Thus the product gives the three low XOR bits, including the known zero least-significant bit. For distinct odd operands of the same bit width $b$, let $d$ be the final joining layer of the two-word graph for $p\Vert q$ and $q\Vert p$, with positions counted from the left starting at one. Then

$$
b=\left\lceil\frac{\operatorname{bitlength}(N)}2\right\rceil,
\qquad d=2b-\nu_2(p-q).
$$

| Product observation | Direct conclusion |
| --- | --- |
| $N\bmod4=3$ | $d=2b-1$ exactly |
| $N\bmod8=5$ | $d=2b-2$ exactly |
| $N\bmod8=1$ | $d\le2b-3$ |

The streaming construction in the proof uses one scan of a binary input of length $B$, taking $O(B)$ bit operations and $O(\log B)$ auxiliary space. This is a bound on that described construction, not an asymptotic measurement of the bounded Python fixture. The equal-width promise is assumed, not tested. The result determines a structural feature without recovering factors; it does not construct the full labelled graph. The proof includes examples showing why the residue-one bound and the modulo-eight precision must be stated exactly.

The [separate fixed predictor](../../code/algebraic-sequences/round16/product_join/predictor.py) receives only $N$. Across the existing 33-case catalogue it correctly predicts all 33 widths and low-three-XOR residues, gives 28 exact joins, and gives valid bounds on the remaining five. These counts concern structural predictions, not factor recoveries. [All prediction records](../../artifacts/algebraic-sequences/round16/product_join/results.json) are included. This follow-up accompanies the seven-page paper; its full proof is in the linked note.

## Larger products and stronger residue identities

The next [complete proof note](../../artifacts/algebraic-sequences/round17/proofs/residue_precision_and_distribution.txt) extends the product-only feature:

$$
N\bmod8\in\{3,5\}\ \Longrightarrow\ (p\mathbin{\mathrm{XOR}}q)\bmod16=(N-1)\bmod16,
$$

$$
N\bmod16\in\{3,13\}\ \Longrightarrow\ (p\mathbin{\mathrm{XOR}}q)\bmod32=(N-1)\bmod32.
$$

These congruences hold at every operand width. They increase the number of known low path-difference bits in the qualifying classes. They do not extend exact-join coverage, because those classes already have difference valuation one or two. The key constructive seed is $u(u\mathbin{\mathrm{XOR}}2)\equiv3\pmod{32}$ for every odd $u$.

The note also classifies when a fixed product residue modulo $2^k$ uniquely determines the entire $k$-bit XOR across all odd decompositions in that finite ring. All odd classes work through three bits, four classes work at four bits, four at five bits, and none at six or more bits in that observation model. This does not establish a limitation on full-product methods or restricted prime families. Exact probability laws are proved for explicitly stated uniform residue and odd-integer models, separately from generated-prime frequencies.

The [larger synthetic experiment](../../artifacts/algebraic-sequences/round17/experiment/README.txt) uses 205 fresh products from 64 through 4096 bits, including 100 exactly-1024-bit products. Every claimed feature passed. Its predictor receives only N; validation uses the known generated operands afterwards. The 1024-bit and larger groups use standard RSA key generation. Generation methods and primality-certification limits are recorded.

| Product bits | Cases | Exact joins | Valid bounds | Feature latency, microseconds |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 20 | 17 | 3 | 0.455 |
| 128 | 20 | 16 | 4 | 0.693 |
| 256 | 20 | 14 | 6 | 0.479 |
| 512 | 20 | 11 | 9 | 0.462 |
| 1024 | 100 | 71 | 29 | 0.710 |
| 2048 | 20 | 15 | 5 | 0.480 |
| 4096 | 5 | 3 | 2 | 0.475 |

Latency is the median of nine batch means, each with 100,000 calls on already-stored Python integers. It includes the low-three-bit feature, join classification, both conditional extensions, interpreter overhead, and result allocation. It excludes input parsing, generation, validation, full graph construction, and factor recovery. These diagnostic timings do not establish an asymptotic scaling law. All raw timings and numbers are retained in [results.json](../../artifacts/algebraic-sequences/round17/experiment/results.json); [summary.json](../../artifacts/algebraic-sequences/round17/experiment/summary.json) provides a smaller overview.

## Verification

The [Std-only Lean 4.35.0 companion](../../lean/projects/algebraic-sequences/) contains **44 checked theorems**: 18 for conditional cutoff/extraction and geometric identities, seven for supplied-word XOR transport, 11 for product residues, and eight for the conditional four/five-bit refinements. Its least-divisor hypothesis is explicit. It does not formalize the entire paper, prime-domain reduction, bit complexity, graph classification, probability laws, complete singleton classification, or the interpretation of residues as graph positions.

The fixed Python checks verify:

- 116 coefficient/remainder identities on five tiny products.
- 35 interpolation-node evaluations and four coefficient-level recurrences.
- All 33 distinct prime pairs in the fixed 3-, 4-, 5-, and 6-bit operand intervals.
- 96,576 exhaustive language checks, 255 same-width graph comparisons, and 32 consecutive-product transitions.
- 33 N-only low-XOR predictions, 28 exact join predictions, and five valid join bounds.
- 205 larger synthetic cases: all low-three-bit predictions, 147 exact joins, 58 valid bounds, 98 conditional four-bit predictions, and 45 conditional five-bit predictions passed.
- 21,845 ordered odd-residue pairs across eight fixed moduli, supporting the written residue classification and its modulo-64 base case.

The graph census has 18 unlabelled topologies and 33 different labelled languages. Of 28 same-topology comparisons, nine admit a common layerwise XOR mask and 19 do not. All use known forward-generated factors. No RSA-sized recovery or arbitrary-target solver is included.

## Reproduce

From the repository root, use the commands in the [code README](../../code/algebraic-sequences/README.md). The Lean directory supports **lake build** with the pinned standard toolchain and no external packages. Compile this paper with a standard LaTeX installation:

    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

The TeX entry point includes the files in **sections/**. Full raw records, compressed where useful, accompany source hashes and verification receipts.

Prepared with AI assistance. Public byline: **Dom the Developer**.
