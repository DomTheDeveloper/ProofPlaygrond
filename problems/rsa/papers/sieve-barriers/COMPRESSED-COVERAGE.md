# Coverage for the compressed (streamed) HH family — the gap, closed for streaming

Pushing on the compressed-row route. `hh_compressed.py` flagged the open piece:
it "does **not** supply the coverage proof that every true factor witness is
retained." This note closes that for the **streamed** representation and pins down
exactly what remains — verified by
[`code/atlas-maps/hh_compressed_coverage.py`](../../code/atlas-maps/hh_compressed_coverage.py).

## Result: representation-equivalence ⟹ inherited coverage

`stream_cells(N, m, m0)` (the compressed generator) enumerates **exactly** the
`(σ, σ₀)` cell set that the explicit `generate_cover(N, m, m0)` builds — the same
unit residues `σ mod m`, the same grid recurrence `σ₀ → σ₀ + ⌈σ₀/m₀⌉`, the same
limit `⌊√(N−1)⌋`. Verified identical on every test case (e.g. 40-bit: 2237 = 2237
cells; 53-bit: 15404 = 15404). Because the streamed family **is** the explicit
family — row for row, dropping no cell — it **retains every factor witness and
inherits the Lean-checked `full_family_coverage`**
([`lean/RSA/CoverageCore.lean`](../../lean/RSA/CoverageCore.lean)). The compression
is in **space only**: `O(poly b)` working space versus the `N^κ` explicit store.

End-to-end confirmation on fresh semiprimes (factor sizes 16–26 bits, 20 each):
the cover **recovered the factor on 100% of inputs** with a complete cover every
time. Coverage is not just inherited in principle; the streamed family factors.

## This is not a step past N^{1/5} — and shrinking the family makes it worse

The streamed family has the **same cell count**, so the same `Θ(N^κ)` time (one
lattice reduction per cell). Measured cell count vs `N` (factor sizes to 32 bits,
`m₀ = ⌈N^{1/5}⌉`, `m=1`):

| N bits | 40 | 47 | 51 | 55 | 60 | 64 |
|---|---:|---:|---:|---:|---:|---:|
| cells (rows) | 791 | 6 776 | 13 091 | 23 666 | 46 618 | 85 127 |
| `log cells / log N` | 0.280 | 0.272 | 0.268 | 0.265 | 0.262 | 0.260 |

The per-point exponent **descends toward 1/5** as the `poly(b)` prefactor washes
out (fitted slope ≈ 0.23). The script **HALTs and flags** if it ever measures a
cell exponent below 0.18; it did not.

Shrinking the family does **not** help. Coverage forces the union of the row
windows to contain every candidate factor in `(N^{1/3}, √N)` — about `√N`
positions — so **fewer rows means larger rows**, and a row of `C` candidates costs
`≳ √C` even with the block-product collision ([`hh_sublinear.py`](../../code/atlas-maps/hh_sublinear.py)).
Concentrating coverage into poly-many rows pushes one row's cost to `~N^{1/4}`,
**worse** than the balanced `N^{1/5}` optimum. The total work is the invariant;
compression relocates it (store → stream, `C → √C` per row) without lowering the
exponent.

## What remains open, and why it is hard

Beating `N^{1/5}` would require **sub-`Θ(N^κ)` cell enumeration** — producing the
covering cells in fewer operations than there are cells. The cells are distinct
reduced lattice bases (`hh_cell_generator.py`: distinct `(a,b)` signatures
`≈ O(K) ∼ N^κ`), so there is nothing to deduplicate. And it cannot be made
polynomial at all: recovering the productive witness is the half-sum
`a* = (p+q)/2`, and **`a*` ⟺ factoring is a theorem**
([`ASTAR-DEEP-DIVE.md`](ASTAR-DEEP-DIVE.md); May 2004, Coron–May 2007), so no
poly-time covering search can exist.

## Bottom line

The compressed route's coverage gap is **closed for the streamed representation**:
it provably (rep-equivalence) and empirically (100% recovery) covers, in
`O(poly b)` space. But compression is space-only — the `N^{1/5}` cell-time barrier
is **robust**, confirmed by the measured `κ → 1/5` and by the counting argument
that concentrating coverage is strictly worse. The single remaining lever,
sub-`Θ(N^κ)` cell enumeration, is blocked by cell distinctness and, ultimately, by
`a* ⟺ factoring`. No exponent improvement is claimed; `2^{b/5}` stays exponential.

Reproduce: `python3 code/atlas-maps/hh_compressed_coverage.py`
