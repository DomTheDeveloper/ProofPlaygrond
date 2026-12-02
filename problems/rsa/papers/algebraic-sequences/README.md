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

## Verification

The [Std-only Lean 4.35.0 companion](../../lean/projects/algebraic-sequences/) contains **25 checked theorems** for conditional cutoff/extraction, explicit run arithmetic, natural-number geometric identities, and supplied-word XOR transport. Its least-divisor hypothesis is explicit. It does not formalize the entire paper, prime-domain reduction, bit complexity, or graph classification.

The fixed Python checks verify:

- 116 coefficient/remainder identities on five tiny products.
- 35 interpolation-node evaluations and four coefficient-level recurrences.
- All 33 distinct prime pairs in the fixed 3-, 4-, 5-, and 6-bit operand intervals.
- 96,576 exhaustive language checks, 255 same-width graph comparisons, and 32 consecutive-product transitions.

The graph census has 18 unlabelled topologies and 33 different labelled languages. Of 28 same-topology comparisons, nine admit a common layerwise XOR mask and 19 do not. All use known forward-generated factors. No RSA-sized recovery or arbitrary-target solver is included.

## Reproduce

From the repository root, use the commands in the [code README](../../code/algebraic-sequences/README.md). The Lean directory supports **lake build** with the pinned standard toolchain and no external packages. Compile this paper with a standard LaTeX installation:

    latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex

The TeX entry point includes the files in **sections/**. Full raw records, compressed where useful, accompany source hashes and verification receipts.

Prepared with AI assistance. Public byline: **Dom the Developer**.
