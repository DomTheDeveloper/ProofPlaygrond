# Exact sequence and graph evidence

By **Dom the Developer**.

This directory accompanies [Algebraic Sequences for Prime Products](../../papers/algebraic-sequences/). The [code](../../code/algebraic-sequences/) reproduces all fixed calculations; the [Lean companion](../../lean/projects/algebraic-sequences/) has its own exact compiler receipt.

- **round14/experiment/results.json:** prior tiny graph baseline, read only for the final comparison.
- **round15/proofs/:** complete original written proofs and review.
- **round15/experiment/results.json:** all coefficient, floor, sequence, and row-census records.
- **round15/polynomial_fixture/results.json:** exact rational coefficients, node values, and recurrence residuals.
- **round16/proofs/graph_transport.txt:** complete graph-transfer and generating-polynomial proofs with cost assumptions.
- **round16/experiment/results.json.gz:** the complete fixed forward graph census, gzip-compressed.
- **round16/experiment/summary.json:** compact census totals and scope.
- **verification.json:** publication reproduction and document checks.

The 33-pair graph census uses supplied forward-generated factors. Its 18 unlabelled topologies do not identify its 33 labelled languages. The transport masks and smaller-factor changes are computed from known endpoint words; no N-only prediction or fast factorization result is inferred.

The source hashes in each result refer to the actual repository-layout code used to generate that result. Original detailed proof notes keep their original date. Local compiler receipts include the exact runtime path as provenance; that path is not required to reproduce with the pinned public toolchain.
