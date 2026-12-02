# Evidence for Euclidean Descent in Reverse Multiplication

By **Dom the Developer** · December 2, 2026

[Publication](../../papers/reverse-route-blocks/) ·
[Code](../../code/reverse-route-blocks/) ·
[Lean project](../../lean/projects/reverse-route-blocks/)

## Evidence inventory

| File or directory | Contents |
|---|---|
| [lean-verification.json](lean-verification.json) | Final integrated build, exact source hashes, all 43 public theorem audits, and formal scope |
| [lean-logs/](lean-logs/) | Fresh dependency/module compilation, full axiom audit, and ordinary Lake build |
| [formal/](formal/) | Historical component receipts, proof-scope notes, and their provenance |
| [counting/COUNTING_PROOFS.md](counting/COUNTING_PROOFS.md) | Written exact-count, minimum-descent, direct least-witness, and bit-cost proofs |
| [counting/affine-count-audit.json](counting/affine-count-audit.json) | 111248 signed floor cases; 237006 complete small rectangles and least witnesses; 10000 signed controls; 96 large graphs |
| [counting/affine-minimum-audit.json](counting/affine-minimum-audit.json) | 780624 signed minimum/index cases; 237006 complete small rectangles; 10000 signed controls; 192 large extractions |
| [counting/witness-method-comparison.json](counting/witness-method-comparison.json) | Identical-case least-witness comparison, original bisection timing, later direct timings, operation counts |
| [moments/MOMENT_PROOF.md](moments/MOMENT_PROOF.md) | Written coupled Euclidean recurrence for floor moments |
| [moments/floor-moments-audit.json](moments/floor-moments-audit.json) | 82500 signed floor cases; 107406 rectangles; 21108 singleton extractions; 112 checks across 28 large cases |
| [toy/n-only-box-audit.json](toy/n-only-box-audit.json) | Complete 4042-case small `N`-only recovery experiment and bounded trial baseline |
| [geometry/GEOMETRY_NOTES.md](geometry/GEOMETRY_NOTES.md) | Exact quotient-step law, written exponential family, and product-window cautions |
| [geometry/scan-geometry-results.json](geometry/scan-geometry-results.json) | 1885110 bounded update controls, seven small prime-family examples, and an exact false-branch example |
| [paper-verification.json](paper-verification.json) | Frozen standalone PDF/TeX hashes, clean two-pass build, and visual inspection of all 11 pages |
| [paper-data-verification.json](paper-data-verification.json) | Independent checks of paper tables, quoted medians, domain counts, counterexamples, metadata, and exact code/proof hashes |

The largest local modulus is `2^4096`. These experiments supply an affine
graph and rectangle; they do not recover 4096-bit factors from a product.
The small recovery program's full domain and input digest are recorded.
Its ten-bit-factor median is 50.797 microseconds, compared with 3.416
microseconds for the bounded trial baseline.

## Provenance and reproducibility

Receipts record source hashes, exact input encodings or deterministic input
digests, outcomes, and measured work where applicable. Counting and minimum
sources and receipts are frozen byte-for-byte copies of the original run.
The moment and toy directories retain the original verifier text and
receipt alongside a port-provenance record for the repository-portable
rerun. The geometry directory likewise documents its verifier path port.
Timing values from separate runs should not be treated as synchronized
comparisons.

The integrated Lean receipt supersedes the component build receipts for
the final proof inventory. Historical component receipts retain their
original paths and do not assert that those paths are the final published
layout. See [formal/README.md](formal/README.md).

The [claim register](../../papers/reverse-route-blocks/CLAIMS.md) is the
scope guide. In particular, mathematical finite-sum identities are
formalized, while the Euclidean implementation recurrences and machine-cost
bounds have written proofs and computational audits.

## Paths forward

Any future complete scaling claim should add an exact input model, an
end-to-end correctness theorem, a bound on all constructed or visited
regions, and full-work measurements rather than only final candidate checks.
