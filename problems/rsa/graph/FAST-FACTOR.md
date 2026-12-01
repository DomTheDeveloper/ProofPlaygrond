# How fast can the graph factoring algorithm go? Node-killing vs the treewidth wall

We combined constraint graphs to make the bit-level graph factoring algorithm as
fast as possible, and **measured** where it stops. Code:
[`code/fast_factor.py`](code/fast_factor.py),
[`code/bit_transform_correlation.py`](code/bit_transform_correlation.py).

## Combining the graphs kills nodes — per instance

Three views were fused into one search:

- **standard multiplication graph** → column-carry constraints (the 4-way baseline);
- **fast-multiplication inverse** → *2-adic lifting*: fixing a low bit of `p`
  **forces** the matching low bit of `q` (`q_lo = N·p_lo^{-1} mod 2^i`), so the
  branch factor collapses `4 → 2` and every low column is auto-satisfied;
- **lattice / geometry graph** → the interval `p ∈ [⌈N/(2^k−1)⌉, ⌊√N⌋]`, pruning any
  2-adic class with no member in range;
- **residue / sieve graph** → the Fermat midpoint wheel mod 5040 collapses the
  complementary small-gap search.

Measured search-tree size (factor bits `k = 8…20`):

| k | basic (4-way) | 2-adic+interval | Fermat+wheel | combined |
|---|---:|---:|---:|---:|
| 8 | 283 | 137 | 2 | **2** |
| 12 | 4 158 | 2 044 | 46 | **46** |
| 16 | 92 502 | 45 346 | 6 | **6** |
| 20 | 305 353 | 494 840 | 36 872 | 36 872 |

The combined view is a **median ~90× fewer nodes** than the basic search — real
node-killing. Static graph **reduction** adds a constant kill on top: unit
propagation forces `p₀=q₀=1` and folds the `~2k` dead partial products
(`a_{0j}, a_{i0}`), leaving the irreducible core.

## But the exponent does **not** improve — and that is the whole story

Fitted `log₂(search nodes) / factor bit`:

| method | exponent |
|---|---:|
| basic 4-way | **0.90** |
| 2-adic + interval | 0.97 |
| Fermat + wheel | ~1.0 (gap-dominated) |

Every variant stays `~2^{0.9…1.0·k} = N^{0.45…0.5}` — the node-killing is a
**constant / typical-case** win, not an exponent win. Worse, **this is already
slower than classical** Pollard rho (`N^{1/4}`) and Harvey–Hittmeir (`N^{1/5}`),
which beat bit-graph search by using number-theoretic structure (cycles, product
trees) that the bit circuit does not expose — and GNFS (`L[1/3]`) beats all of
them. **Graph theory on the bit circuit is a dead end for *asymptotic* speed.**

## Why node-killing can't reach the exponent: treewidth is invariant

The reason is structural, and `bit_transform_correlation.py`'s static reduction
makes it concrete: after every simplification the **irreducible core keeps
treewidth `k−1`**. The multiplier's interaction graph contains the **k×k partial-
product grid** coupled by carries, and `tw(k×k grid) = k` (Bodlaender 1998); an
`O(k)` upper bound follows from the 2D layout, so **treewidth = Θ(k)** (a folklore
grid-minor composition, not a single named theorem). Then:

- simplification/compression removes forced or dead nodes — a **constant factor**;
- combining views adds *propagators*, which prune branches — again a **constant /
  typical-case factor**;
- **"graph time compression" = node caching / the context-minimal AND/OR search
  graph** (Dechter–Mateescu 2007): memoizing on separator-contexts makes DFS
  *match* the `2^{treewidth}` inference bound — but **provably does not beat it**;
- none of it lowers the **treewidth / minimum vertex-separator**, which is `Θ(k)`.
  Exact inference (junction tree, bucket elimination, tensor contraction) is
  `2^{Θ(treewidth)} = 2^{Θ(k)}` (Dechter 1999; Markov–Shi 2008), conjecturally
  tight under SETH (Lokshtanov–Marx–Saurabh 2011).

**Correction to a tempting mistake (bit-MITM is N^{1/2}, not N^{1/4}).** The
`N^{1/4}` of Pollard rho / Shanks SQUFOF / Pollard–Strassen is *number-theoretic*
baby-step-giant-step (the √ of the `[1,√N]` divisor range, or cycles / quadratic
forms) — **not** a vertex separator of the bit graph. Splitting the *bits* of `p`
into halves does **not** decouple the problem: `N ≡ 0 (mod p)` is not additively
separable in `p`'s bits, because carries couple every column. The literal graph
separator here is `Θ(k)` (a column of `k` variables; `Θ(√V)` with `V=Θ(k²)` gates,
**planar or not** — planarity is a red herring), so bit-level cutset conditioning /
MITM costs `2^{Θ(k)} = N^{1/2}` — no better than trial division, and strictly worse
than the algebraic `N^{1/4}`. Reaching `N^{1/4}` requires *leaving the graph* for
number theory.

This is the same wall as the missing-digits NP-completeness and `a* ⟺ factoring`
([`../papers/sieve-barriers/ASTAR-DEEP-DIVE.md`](../papers/sieve-barriers/ASTAR-DEEP-DIVE.md)):
no amount of graph combination makes a densely-coupled constraint graph tree-like.
`fast_factor.py` **HALTs** if the combined search ever fits a sub-exponential
exponent with correct factoring; it does not.

## The min-bit-transformation correlation (the requested pattern)

Does the minimum number of bit transformations predict factoring difficulty?
**No N-only one does.** Raw correlations look high (~0.8–0.9) but are a pure
**scale artifact** — every quantity grows with bit length. Controlling for bit
size (partial correlation vs `N_bits`):

| predictor of 2-adic difficulty | raw \|r\| | partial \|r\| (bit-size controlled) |
|---|---:|---:|
| forward transforms (and-gates = popcount(p)·popcount(q)) | 0.85 | **0.34** |
| popcount(N) — **N-only** | 0.82 | **0.06** |
| factor gap (hidden) | 0.88 | ~0* |

Only the **forward** transform count — the popcount structure of the *actual
factors* — carries a weak signal, and it needs `p, q`. The **N-only** proxy
`popcount(N)` collapses to noise. (*The gap shows ~0 here because the *2-adic*
search is gap-independent; the gap instead drives a *Fermat* search.) So there is
**no N-only minimum-bit-transformation count that predicts difficulty** — the only
thing that does is the hidden factors' own structure. `a* ⟺ factoring`, once more.

## Grounding (literature)

The picture matches what is known, and the blunt answer to "is any graph-theoretic
sub-exponential factoring known?" is **no** — only GNFS (`L_N[1/3]`, Buhler–Lenstra–
Pomerance 1993) and ECM (`L_p[1/2]`, H. W. Lenstra 1987) are sub-exponential, and
both work by generating smooth relations and doing linear algebra over `F₂`, i.e.
*algebraic number theory*, not graph surgery on the multiplier.

- **Factoring as SAT/CSP, and why it stalls.** Horie–Watanabe, "Hard Instance
  Generation for SAT," ISAAC 1997 (the FACT→SAT reduction); Purdom–Sabry's CNF
  factoring generator; **Mosca–Verschoor, arXiv:1902.01448 / *Sci. Rep.* 2022** —
  the definitive benchmark, concluding "no evidence that this is a viable path
  toward factoring large numbers" (SAT-only tops out at a few tens of bits vs
  RSA-250 at 829 bits by NFS); Bright et al., arXiv:2406.20071 (SAT+lattice helps
  only when factor bits are already leaked). Proof-complexity root cause:
  **Liew, "Associativity of Multiplication Is Hard for Resolution," arXiv:2610.08988
  (2026)** — an *exponential* resolution lower bound for array and Wallace-tree
  multiplier encodings, i.e. the logic CDCL searches cannot do carry arithmetic
  efficiently. (The random-3-SAT "phase transition" is a red herring here —
  factoring CNFs are structured and always satisfiable.)
- **Treewidth `Θ(k)` ⟹ `2^{Θ(k)}` for all structure-exploiting exact methods.**
  `tw(k×k grid)=k` (Bodlaender, *TCS* 1998; Robertson–Seymour grid-minor); inference
  is exponential in induced width/treewidth (Dechter, "Bucket Elimination," *AIJ*
  1999); tensor-network contraction costs `T^{O(1)}·exp(O(tw))` with optimal order =
  optimal tree decomposition (Markov–Shi, *SICOMP* 2008); and this is tight under
  SETH (Lokshtanov–Marx–Saurabh, SODA 2011). Caching/AND-OR search (Dechter–Mateescu,
  *AIJ* 2007) *matches* but never beats it.
- **Representation blow-up.** The middle output bit of an `n`-bit multiplier needs
  OBDDs of size `≥ 2^{n/8}` for *every* variable order (Bryant, *IEEE TC* 1991);
  ZDD/AOMDD/tensor widths are `2^{Θ(tw)}` likewise. The *set of factorizations*
  cannot be compressed below the treewidth wall.
- **Separators.** Lipton–Tarjan, *SIAM J. Appl. Math.* 1979 — but with `V=Θ(k²)`
  gates a separator is `Θ(√V)=Θ(k)`, so cutset conditioning is `2^{Θ(k)}=N^{1/2}`.
  The genuine `N^{1/4}` is algebraic: Pollard rho (*BIT* 1975), Shanks SQUFOF
  (Gower–Wagstaff, *Math. Comp.* 2008), Pollard–Strassen (Bostan–Gaudry–Schost,
  *SICOMP* 2007; Costa–Harvey 2014; Hittmeir 2018).

These lower bounds are for the *inference/representation/resolution* model — they do
**not** prove factoring hard in general (that is open). They prove exactly the claim
here: the **bit-level graph/SAT/CSP program cannot beat exponential, and treewidth
`Θ(k)` is why.** Node-killing, compression, graph-combination and caching are all
constant-to-polynomial wins inside that wall.

**Bottom line:** we *can* kill nodes like crazy (≈90× per instance, plus constant
compression), and that is worth having for small/structured inputs — but it is a
constant-factor game. The exponential wall is the treewidth of `K(k,k)`, invariant
under simplification, compression, and graph combination. The genuinely fast
routes (rho, HH, GNFS) live in number theory, not in the bit circuit.
