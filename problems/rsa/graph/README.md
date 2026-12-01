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
| [`code/export_graph_data.py`](code/export_graph_data.py) | emit `data.json` for the explorer |
| `index.html`, `data.json` | the static, no-backend visualizer |

## Roadmap

Start low-bit (here: 8–12 bit `N`), find the graph algorithms that read the
structure best, then extend the same machinery to **backward transformations for
`p+q`, `p−q`, `σ(N)`** and other factor constants — the inverse graphs of those
maps — to see whether any is less densely coupled than `K(k,k)`. (Spoiler from the
atlas: they are all equivalent to factoring, so none escapes the treewidth wall —
but the graphs differ, and the differences are the interesting part.)
