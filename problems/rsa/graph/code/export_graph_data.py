"""Export multiplication-graph data (nodes, edges, layout, critical path, bit
routes, structural stats) for several small semiprimes -> graph/data.json for the
static visualizer. No deps."""
import json
from pathlib import Path

from mult_graph import build, critical_path, forward_stats, interaction_graph, bit_routes, _adj


def layout(graph):
    """Layered positions: inputs bottom, partials, columns, carries, outputs top.
    x ~ column index c, y ~ stage."""
    k = graph["k"]
    pos = {}
    for i in range(k):
        pos[f"p{i}"] = (i + 0.5, 0.0)
        pos[f"q{i}"] = (i + 0.5, 0.6)
    for name, d in graph["nodes"].items():
        if d["type"] == "partial":
            i, j = map(int, name[1:].split("_"))
            pos[name] = ((i + j) + 0.5 + 0.12 * (i - (k - 1) / 2), 1.6)
        elif d["type"] == "column":
            c = int(name[3:]); pos[name] = (c + 0.5, 2.8)
        elif d["type"] == "carry":
            c = int(name[3:]); pos[name] = (c + 1.0, 3.4)
        elif d["type"] == "output":
            c = int(name[1:]); pos[name] = (c + 0.5, 4.2)
    return pos


def one(p, q):
    g = build(p, q)
    k = g["k"]
    pos = layout(g)
    depth, cpath = critical_path(g)
    stats = forward_stats(g)
    inter = interaction_graph(k)
    routes = {f"p{i}": bit_routes(g, f"p{i}")["reachable_outputs"] for i in range(k)}
    routes.update({f"q{j}": bit_routes(g, f"q{j}")["reachable_outputs"] for j in range(k)})
    nodes = [{"id": n, "type": d["type"], "val": (d["val"] if isinstance(d["val"], int) else None),
              "x": round(pos[n][0], 3), "y": round(pos[n][1], 3)}
             for n, d in g["nodes"].items() if n in pos]
    return {
        "label": f"{p*q} = {p} x {q}", "N": p * q, "p": p, "q": q, "k": k,
        "bits_N": (p * q).bit_length(),
        "nodes": nodes,
        "edges": [[s, d] for s, d in g["edges"] if s in pos and d in pos],
        "critical_path": cpath, "critical_path_len": depth,
        "routes": routes,
        "stats": {"nodes": stats["nodes"], "edges": stats["edges"],
                  "node_types": stats["node_types"], "max_fanin": stats["max_fanin"],
                  "max_fanout": stats["max_fanout"], "max_carry_bits": stats["max_carry_bits"]},
        "interaction": inter,
    }


EXAMPLES = [(3, 5), (3, 7), (11, 13), (13, 11), (7, 13), (11, 23), (13, 29), (23, 29)]

ALGORITHMS = [
    {"name": "Critical path (longest path)", "kind": "forward", "finds": "circuit depth = the ripple carry chain",
     "cost": "O(V+E) topological DP", "note": "the carry chain is the critical path; fast multipliers break it with carry-save trees"},
    {"name": "Bit-route reachability (BFS/DFS)", "kind": "forward", "finds": "which output bits an input bit can affect",
     "cost": "O(V+E) per source", "note": "p_i reaches columns >= i and, via carries, every higher output bit"},
    {"name": "Interaction-graph treewidth", "kind": "inverse", "finds": "K_{k,k} coupling => treewidth k",
     "cost": "structural", "note": "exact junction-tree DP is 2^{Theta(k)}: the AND partial products make it dense"},
    {"name": "Column-carry 2-adic search", "kind": "inverse", "finds": "p,q LSB-first with carry as state",
     "cost": "~2^{0.9 k} nodes (measured)", "note": "a path/automaton over columns; exponential, treewidth-forced"},
    {"name": "Meet-in-the-middle separator", "kind": "inverse", "finds": "split low/high bit halves",
     "cost": "~2^{k} per side", "note": "a vertex separator of K_{k,k} still has ~k variables each side"},
]


def main():
    data = {
        "what": "integer multiplication N=p*q as a bit-level circuit graph; graph algorithms on the forward DAG and the inverse (factoring) constraint graph",
        "examples": [one(p, q) for p, q in EXAMPLES],
        "algorithms": ALGORITHMS,
        "invariant": "the inverse graph is K_{k,k} (treewidth k); every graph algorithm here is exponential in k -- no poly factoring. Consistent with missing-digits NP-completeness and a* <=> factoring.",
    }
    out = Path(__file__).resolve().parents[1] / "data.json"
    out.write_text(json.dumps(data))
    print("wrote", out, "examples:", len(data["examples"]), "bytes:", out.stat().st_size)


if __name__ == "__main__":
    main()
