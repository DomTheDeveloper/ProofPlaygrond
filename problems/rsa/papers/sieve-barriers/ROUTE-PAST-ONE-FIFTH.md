# Analysis: what a route past the one-fifth barrier must change

This is a working analysis of the actual-row barrier proved in
[`actual-row-barrier.tex`](actual-row-barrier.tex) (Theorem
`thm:actual-hh-one-fifth`). It is commentary on the existing theorem and the
paper's stated open routes — **not** a new theorem and **not** a claim of an
improved algorithm. The exponents below are read off the proof; the only new
content is the crossover arithmetic in §2 and the mapping to our code in §3.

Throughout, even an exponent improvement would stay exponential in the bit
length: `N^{1/6} = 2^{b/6}`. None of this is a path to RSA-280.

## 1. The barrier in one paragraph

Write `K = m·m₀ = N^{κ+o(1)}`, `0<κ<1/3`, fresh modulus `L ≤ N^A`. For the
*explicit* representation (every nonempty source cell recorded; every exactly
accepted baby index retained, sharing/translations/unions allowed) the proof
forces two sizes:

- **cell records** `R_* ≥ N^{κ−o(1)}` — there are `Ω(m₀·φ(m))` nonempty cells
  with starts in `[√N/4, √N/2)`;
- **axis baby entries** `C_* ≥ N^{δ−o(1)}`, `δ = 1/2 − 3κ/2`.

The axis term is the crux. At the grid point `s_*` near `T/2`, `T=√(N/K)`, the
HH shortness bound `|a|N/s ≤ 2√(NK)` gives `|a| ≤ 2s_*/T < 1`, so **`a=0`** and
`b=±tm`. The weighted value collapses to `u = a·y + b·x = b·x`. For *any* source
`x` coprime to `L`, choosing `y = N·x⁻¹ (mod L)` solves `xy≡N` and yields that
same `u=bx` — so the exact fresh-prime mask (and, by the corollary, prime-power
or full-`L` feasibility) **accepts every unit `x`**. Inclusion–exclusion then
forces `C_* ≈ M_σ·φ(L)/L = Θ(T/K) = N^{1/2−3κ/2}` retained indices. The residue
sieve, which gives a `(ℓ+legendre(N,ℓ))/2` density off-axis, prunes *nothing* on
the axis. Minimizing `max{κ, 1/2−3κ/2}` gives the barrier `≥ N^{1/5}` at `κ=1/5`.

## 2. Why the known axis fallback does not, by itself, reach one sixth

The theorem explicitly excludes "an alternate treatment of the axis region."
The paper names the cheapest known one: a deterministic small-factor search up
to `T`, at cost `O(T^{1/2} log³N)` (Harvey, Prop. 2.5), with

    T = N^{(1−κ)/2},   so   axis-fallback cost = N^{(1−κ)/4 + o(1)}.

Replacing the forced axis baby-list exponent `1/2−3κ/2` by `(1−κ)/4` changes the
total forced cost to `max{ κ , (1−κ)/4 }` (plus the off-axis baby lists, which
the quadratic masks *do* prune). But:

| κ | cells `N^κ` | axis baby `N^{1/2−3κ/2}` | axis fallback `N^{(1−κ)/4}` | max{κ, fallback} |
| ---: | ---: | ---: | ---: | ---: |
| 1/5 ≈ 0.200 | 0.200 | 0.200 | 0.200 | **0.200** |
| 1/6 ≈ 0.167 | 0.167 | 0.250 | 0.208 | 0.208 |
| 0.18 | 0.180 | 0.230 | 0.205 | 0.205 |

`max{κ, (1−κ)/4}` is **also minimized at κ=1/5**, with value `1/5` (solve
`κ=(1−κ)/4`). So swapping in the small-factor fallback replaces the `N^{1/4}`
axis list at `κ=1/6` with `N^{5/24}`, but `5/24 ≈ 0.208 > 1/5`: going to `κ=1/6`
is then *worse* than staying at `κ=1/5`. **The axis fallback alone ties the
barrier; it does not break it.** This is why the paper calls the one-sixth
savings "conditional."

Breaking `1/5` therefore needs **two** things at once:

1. **Compressed / deduplicated cell generation** that represents the required
   cells with fewer than `N^κ` explicit records — beating the cell floor. The
   only structural lever the paper supplies is `gcd(a,b)=gcd(a,m)∣m` with an
   occupancy of `O(min{R,L,K})` distinct centered signatures: many cells share
   a signature, so a compressed family *could* be smaller than its member count.
   No construction with a proven coverage guarantee is known.
2. **Implicit handling of the forced axis set** — either the small-factor
   fallback (above) *and* a lowered cell cost so `κ` is no longer the floor, or
   an implicit product/evaluation that tests the collision over the axis
   progression without materializing its `N^δ` accepted indices.

A faster method must still carry a coverage proof that every true factor witness
remains reachable, plus a complete account of base construction, collision
processing, verification and storage.

## 3. What our code does and does not escape

- `hh_collision.py` already has the *ingredients* of the implicit route — exact
  modular polynomial arithmetic (`_mul` via Kronecker packing), product/
  remainder trees (`_product_tree`, `_evaluate`), and the block-product order
  guard (`order_guard`). **But** `collide()` currently **materializes** the baby
  table: `babies = [(k, pow(alpha,k,N)) for k in _accepted_indices(...)]`. On a
  forced-axis row that list is exactly the `N^δ` set the barrier charges, so our
  implementation is in the *explicit* regime the theorem covers. It does not yet
  escape.
- `residue-lifts/compressed.py` represents accepted sum sets as disjoint
  arithmetic-progression cylinders *without expansion* (`count_interval`,
  `iterate`, `select`). This is the natural data structure for the implicit
  route, but it is not wired into the collision stage.

**Concrete (hard) research target this analysis points to:** an *axis-aware*
collision that (a) detects forced-axis rows (`a=0`), (b) handles their source
range by the deterministic small-factor search to `T` rather than enumerating
their baby lists, and (c) evaluates the off-axis collision over the compressed
cylinder representation via multipoint evaluation, never materializing a
`N^δ` list. Per §2 this could reach the `κ=1/5`-tying regime cleanly, and would
reach `1/6` **only if** paired with a compressed cell generator that provably
beats the `N^κ` cell floor. Both pieces need coverage proofs we do not have.

A first step of this target is prototyped in
[`../../code/atlas-maps/hh_axis.py`](../../code/atlas-maps/hh_axis.py): it reads
`generate_cover`'s forced-axis classification and routes the axis source range
`[N^{1/3}, T]` to a small-factor search instead of materializing the
`axis_useful_index_positions` baby list. On an unbalanced input with a factor in
the axis band it recovers the factor while avoiding ~10^5 explicit baby entries
(`√T` exponent well below the baby-list exponent); on the balanced paper example
the factors sit above `T`, so — honestly — it does not reach them. This moves
the axis handling out of the explicit regime but does not implement the implicit
compressed-cylinder evaluation of the off-axis rows, nor the compressed cell
generator; both still need coverage proofs we do not have.

A second step is prototyped in
[`../../code/atlas-maps/hh_compressed.py`](../../code/atlas-maps/hh_compressed.py):
it counts a row's accepted index set from its CRT residues *without scanning the
window*, and streams the collision accumulation in blocks so peak memory is
`O(block)` not `O(C)` (verified against explicit enumeration — same count, same
collision product, no index dropped; e.g. peak `1715 → 110`). This is the
compression/memory half of the implicit route. It does **not** yet achieve the
`o(C)` element-work *time* (that needs multipoint evaluation of the collision
over the compressed form), and carries no coverage proof — so on its own it does
not escape the barrier, which charges element work, not just memory.

The `o(C)`-time piece is then prototyped in
[`../../code/atlas-maps/hh_sublinear.py`](../../code/atlas-maps/hh_sublinear.py):
when the accepted indices form an arithmetic progression, the collision product
`∏_j (G − c·βʲ)` is a geometric-progression product, computed in **`O~(√C)`
multiplications** by the same rectangular-block multipoint evaluation
`order_guard` already uses (verified equal to the explicit `O(C)` product on 161
random cases; ~3× faster at `C=10⁶` with the speedup growing as `√C` vs `C`).
This is a genuine time improvement over the streaming step — but the cost line
is explicit: `√C = N^{δ/2}` multiplications is **still exponential in `b`**, not
polynomial, so it is *not* an `𝓛→𝓡∖𝓛₀` poly crossing. Composing the compressed
representation (step 2) with this evaluation (step 3) gives bounded memory and
`√C` time for the off-axis collision, but reaching `1/6` still needs the
compressed *cell generator* and, above all, the covering-row **coverage proof**,
which remain open.

The compressed *cell generator* is prototyped in
[`../../code/atlas-maps/hh_cell_generator.py`](../../code/atlas-maps/hh_cell_generator.py):
it streams every source cell from the grid recurrence and the `φ(m)` residues in
**`O(poly b)` working space**, beating the explicit list's `N^κ` *storage*. It
also measures the signature lever: at 40 bits the distinct centered signatures
are ~20× fewer than the cells — but `distinct_ab ≈ O(K)` confirms the product-range
bound, so the compressed representation is still `Θ~(N^κ)` (the 20× is a
log/const factor, **not** a floor-beat), and generating the cells is still
`Θ(#cells) ~ N^κ` lattice reductions. So the generator beats the **working-space**
floor only; it does **not** beat the `N^κ` time/representation floor, matching
the paper's own remark that this structure "does not itself remove the cost of
explicitly creating every source-cell record." The genuine barrier past `1/6`
remains the covering-row **coverage proof**, unbuilt.

**Bottom line.** The `N^{1/5}` barrier is robust even to the known axis
fallback; the conditional `1/6` needs compressed cell generation *and* implicit
forced-set handling, neither constructed. And `2^{b/6}` is still exponential —
this is sharper structure, not a step toward factoring RSA-280.
