# Multiplication Graph

A view of integer multiplication `N = p·q` as an explicit **bit-level circuit
graph**, and of **factoring** as the same graph read backwards. Open
[`index.html`](index.html) (served over HTTP) to explore it; the code is in
[`code/`](code/).

## The idea

Multiplication of two `k`-bit numbers is a combinational circuit:

```
inputs p_i, q_j  →  partial products a_ij = p_i ∧ q_j  →  columns (c = i+j)
                 →  ripple carries  →  output bits N_c
```

`graph/code/mult_graph.py` builds this DAG exactly. Then:

- **Critical path (longest path).** The circuit's depth is the **ripple carry
  chain** — the serial dependency that fast multipliers (carry-save trees) exist to
  break. For `143 = 11·13` the depth is 11, almost all of it carries.
- **Bit routes.** For any input bit, its directed paths to the output bits are the
  *routes its influence takes*: `p_i` reaches column `i` directly, then every higher
  output bit **through the carry chain**. The explorer highlights these.

## Factoring = the inverse graph, and why graph theory doesn't crack it

Reading the graph backwards — given `N`, find `p, q` — is the
[missing-digits / binary-long-multiplication](../missing-digits) problem. Its
**variable-interaction graph is the complete bipartite graph `K(k,k)`**: every
`p_i` shares the partial-product constraint `a_ij` with every `q_j`. Therefore:

- **treewidth = `k`**, so exact junction-tree / dynamic-programming inversion costs
  `2^{Θ(k)}` — exponential in the factor bit length;
- the **column-carry 2-adic search** (a path/automaton over columns, carry as
  state) is implemented in `code/graph_factor.py` and **measured** at `~2^{0.9 k}`
  search-tree nodes — exponential, as the treewidth forces;
- a **meet-in-the-middle** split is still `~2^k` per side, because a vertex
  separator of `K(k,k)` keeps `~k` variables on each side.

So the graph algorithms **expose the structure** (the carry chain, the dense AND
coupling, treewidth `k`) but give **no polynomial factoring**: the multiplication
graph is too densely connected to be tree-like. This is the graph-theoretic shadow
of the missing-digits NP-completeness and of `a* ⟺ factoring`
([`../papers/sieve-barriers/ASTAR-DEEP-DIVE.md`](../papers/sieve-barriers/ASTAR-DEEP-DIVE.md)).
`code/graph_factor.py` **HALTs and flags** if the measured search ever looks
sub-exponential; it does not.

## Files

| file | what |
|---|---|
| [`code/mult_graph.py`](code/mult_graph.py) | build the forward DAG; critical path; bit routes; interaction graph / treewidth |
| [`code/graph_factor.py`](code/graph_factor.py) | graph algorithms on the inverse graph; measured exponential search |
| [`code/supergraph.py`](code/supergraph.py) | **the supergraph** — one root, one leaf; engines as paths; path/family-killing reaches `N^{1/4}` |
| [`code/backchannel.py`](code/backchannel.py) | blackboard where engines publish/consume constraints (measured ~6.7× sieve speedup; floor = best member) |
| [`code/intersection.py`](code/intersection.py) | intersecting domains (Dixon `L[1/2]` → GNFS `L[1/3]`); GNFS + matrix-mult paths on the graph |
| [`code/fast_factor.py`](code/fast_factor.py) | **combine** the multiplication / 2-adic / lattice / sieve graphs to kill nodes; measure the plateau |
| [`code/bit_transform_correlation.py`](code/bit_transform_correlation.py) | does the min number of bit transformations predict factoring difficulty? (scale-controlled) |
| [`code/export_graph_data.py`](code/export_graph_data.py) | emit `data.json` for the explorer |
| `index.html`, `data.json` | the static, no-backend visualizer |

## The supergraph (one root, one leaf, no escape)

See [`SUPERGRAPH.md`](SUPERGRAPH.md). The bit-circuit node graph above is the
**wrong** object for *search* (it kills nodes; treewidth makes it exponential).
The right object is the **supergraph over candidate states**: a single **root**
(*"the factor is in `(1,√N]`"*), a single **leaf** (`FOUND`), every path leading to
the leaf (**no escape** — soundness), and every known engine (trial, Fermat,
sawtooth comparator, Pollard–Strassen product tree, **HH covering sieve**, rho,
GNFS, Shor) a **path** inside it. One move kills a whole **path/family**: a
directional step kills a half, the product tree tests an entire interval at once.
It is **never slower than its best member** (it *contains* them), and
[`supergraph.py`](code/supergraph.py) measures the deterministic backbone at
**`2^{0.25 b} = N^{1/4}`** ring operations — the classic deterministic exponent,
vs the exponential bit search. Still exponential (best deterministic path `N^{1/5}`
HH; GNFS `L[1/3]` and Shor `poly(b)` are faster subgraphs).

## The theoretical complexity, derived first (then verified)

See [`COMPLEXITY-DERIVATION.md`](COMPLEXITY-DERIVATION.md). Working the math before
coding: each move gets a cost and a shrinkage factor. **Move I** (interval product
test) costs `Õ(√W)`; **Move II** (path-killing / directional binary search) sums to
`Õ(√D)` — the *same*, comparator-bound; **Move III** (residue sieve) reduces the
*midpoint* domain by `~½` per prime but the **divisor domain is irreducible**
(density exactly 1 — N mod ℓ excludes no residue of `p`); **Move IV** (smooth-
relation intersection) gives QS `L[1/2]` → GNFS `L[1/3]`. The **combination theorem**
(a cheap published constraint pins `O(1)` factor-location bits, by `a*⟺factoring`)
forces `combined-exponent = min member`. Result:

```
deterministic combined exponent = N^{1/5} (HH);   general = L_N[1/3] (GNFS).
```

`domain_reduction.py` **verifies the load-bearing steps numerically**: divisor
density `= 1.0` (irreducible), midpoint `= 0.497` (~½), resolve cost exponent
`= 0.50` (`√W`). No domain reduction / collapse / path-killing / backchannel is
lower; the one thing that would change it is a poly-time N-only factor locator,
which `a*⟺factoring` rules out.

## Intersecting domains, the backchannel, GNFS, matrix-mult

See [`INTERSECTION.md`](INTERSECTION.md). Intersecting algorithm *domains* is the
real source of factoring's best complexity — Dixon/QS intersect smooth relations
(`L[1/2]`); **GNFS intersects two number fields (`L[1/3]`, the record route)**,
both now on the graph (`intersection.py` implements Dixon end to end). A
**backchannel** (`backchannel.py`) where engines publish/consume constraints gives
a measured **~6.7× sieve speedup** and best-case dispatch — but balanced RSA falls
through to the best member (Pollard–Strassen `N^{1/4}`); sharing does not lower the
exponent, and the intersection floor is `L[1/3]` (unbeaten since 1993). The
**matrix-mult path** (AlphaEvolve 4×4:48; `ω≤2.371552`) is registered where it
honestly applies — the deterministic Pollard–Strassen engine (Bostan–Gaudry–
Schost) — **not** as a GNFS speedup (GNFS uses *sparse* Block Wiedemann/Lanczos).

## How fast can we make it? (node-killing vs the wall)

See [`FAST-FACTOR.md`](FAST-FACTOR.md). Combining the graphs **kills nodes hard**
per instance (median ~90× fewer than the basic search: the 2-adic lift forces `q`,
the Fermat residue wheel collapses small-gap cases) — but the **exponent does not
improve** (`~N^{0.9..1.0}`, *worse* than classical rho `N^{1/4}` / HH `N^{1/5}`,
which use number-theoretic structure the bit circuit doesn't expose). The
treewidth `Θ(k)` of `K(k,k)` is invariant under simplification, compression and
"graph time compression" (= AND/OR node caching, which *matches* `2^{treewidth}`
but provably can't beat it). And no N-only *minimum-bit-transformation* count
predicts difficulty once bit-size scale is controlled for — the only predictor is
the hidden factors' own structure. Literature-grounded (treewidth: Bodlaender 1998,
Dechter 1999, Markov–Shi 2008; BDD blow-up: Bryant 1991; SAT-factoring: Mosca–
Verschoor 2022; resolution lower bound: Liew 2026).

## Roadmap

Start low-bit (here: 8–12 bit `N`), find the graph algorithms that read the
structure best, then extend the same machinery to **backward transformations for
`p+q`, `p−q`, `σ(N)`** and other factor constants — the inverse graphs of those
maps — to see whether any is less densely coupled than `K(k,k)`. (Spoiler from the
atlas: they are all equivalent to factoring, so none escapes the treewidth wall —
but the graphs differ, and the differences are the interesting part.)
