# Exact sequence and graph evidence

By **Dom the Developer**.

This directory accompanies [Algebraic Sequences for Prime Products](../../papers/algebraic-sequences/). The [code](../../code/algebraic-sequences/) reproduces all fixed calculations; the [Lean companion](../../lean/projects/algebraic-sequences/) has its own exact compiler receipt.

- **round14/experiment/results.json:** prior tiny graph baseline, read only for the final comparison.
- **round15/proofs/:** complete original written proofs and review.
- **round15/experiment/results.json:** all coefficient, floor, sequence, and row-census records.
- **round15/polynomial_fixture/results.json:** exact rational coefficients, node values, and recurrence residuals.
- **round16/proofs/graph_transport.txt:** complete graph-transfer and generating-polynomial proofs with cost assumptions.
- **round16/proofs/product_join.txt:** complete product-residue, low-XOR-bit, and join-coordinate proofs, with input costs and precise limits.
- **round16/experiment/results.json.gz:** the complete fixed forward graph census, gzip-compressed.
- **round16/experiment/summary.json:** compact census totals and scope.
- **round16/product_join/results.json:** separate N-only predictions on all 33 fixed cases: 33 correct low-XOR residues, 28 exact joins, and five valid bounds.
- **round17/proofs/:** complete conditional four/five-bit refinements, finite-ring singleton classification, probability models, scaling analysis, and review.
- **round17/residue_catalog/results.json:** 21,845 ordered residue-pair checks across eight fixed tiny moduli, including all modulo-64 ambiguity witnesses.
- **round17/experiment/results.json:** 205 fresh synthetic products through 4096 bits, their known forward labels, all feature predictions, and raw batch timings.
- **round17/experiment/summary.json:** group counts, timing summaries, environment, and source hashes for the larger-product fixture.
- **verification.json:** publication reproduction and document checks.

The 33-pair graph census uses supplied forward-generated factors. Its 18 unlabelled topologies do not identify its 33 labelled languages. The transport masks and smaller-factor changes are computed from known endpoint words. The separate product-residue fixture predicts a limited structural feature directly from N; it does not recover factors or construct complete graph labels.

The source hashes in each result refer to the actual repository-layout code used to generate that result. Original detailed proof notes keep their original date. Local compiler receipts include the exact runtime path as provenance; that path is not required to reproduce with the pinned public toolchain.

The larger-product fixture validates a small structural observable at cryptographic input widths. All 205 low-three-bit predictions passed, along with 147 exact joins, 58 valid bounds, 98 four-bit predictions, and 45 five-bit predictions. Its stored-integer timings do not measure factor recovery or full graph construction. The probability theorems in the proof note have explicit uniform residue or odd-integer models; observed prime-generation frequencies are separate data.
