"""Integer multiplication N = p*q as an explicit bit-level circuit GRAPH, and the
inverse (factoring) constraint graph. Pure Python, no deps.

Forward DAG (array multiplier): inputs p_i, q_j; partial products a_ij = p_i AND
q_j feeding column i+j; a ripple of column accumulators col_c and carries cry_c
producing the output bits N_c. "The routes the bits moved in" are the directed
paths inputs -> ... -> outputs; the critical path is the carry chain.

Inverse graph (factoring): unknown bits p_i, q_j and carries, with one constraint
per column  sum_{i+j=c} p_i q_j + carry_in = N_c + 2 carry_out. The variable
INTERACTION graph on {p_i} u {q_j} is the COMPLETE BIPARTITE graph K_{k,k} -- every
p_i shares a constraint with every q_j through a_ij -- so its treewidth is k. That
is the graph-theoretic reason exact graph DP / junction-tree factoring is
2^{Theta(k)}: the AND coupling makes the problem densely connected. We apply graph
algorithms (longest path, column elimination frontier = pathwidth, separators) and
measure these structural quantities on low-bit instances.
"""
from itertools import product


def build(p, q, k=None):
    """Forward multiplication DAG for p*q with k-bit operands (k inferred if None)."""
    if k is None:
        k = max(p.bit_length(), q.bit_length(), 1)
    pb = [(p >> i) & 1 for i in range(k)]
    qb = [(q >> j) & 1 for j in range(k)]
    nodes = {}           # name -> {"type":..., "val":...}
    edges = []           # (src, dst)
    def add(name, typ, val=None):
        nodes[name] = {"type": typ, "val": val}
    for i in range(k):
        add(f"p{i}", "input_p", pb[i])
    for j in range(k):
        add(f"q{j}", "input_q", qb[j])
    # partial products
    for i, j in product(range(k), range(k)):
        name = f"a{i}_{j}"
        add(name, "partial", pb[i] & qb[j])
        edges.append((f"p{i}", name)); edges.append((f"q{j}", name))
    # columns + ripple carry
    ncols = 2 * k
    carry = 0
    for c in range(ncols):
        col = f"col{c}"
        contributors = [f"a{i}_{c - i}" for i in range(k) if 0 <= c - i < k]
        wc = sum(nodes[a]["val"] for a in contributors)
        add(col, "column", None)
        for a in contributors:
            edges.append((a, col))
        if c > 0 and f"cry{c-1}" in nodes:
            edges.append((f"cry{c-1}", col))
        total = wc + carry
        nbit = total & 1
        carry = total >> 1
        add(f"N{c}", "output", nbit)
        edges.append((col, f"N{c}"))
        if carry:
            add(f"cry{c}", "carry", carry)
            edges.append((col, f"cry{c}"))
    return {"k": k, "p": p, "q": q, "N": p * q, "nodes": nodes, "edges": edges, "ncols": ncols}


def _adj(edges):
    succ, pred = {}, {}
    for s, d in edges:
        succ.setdefault(s, []).append(d)
        pred.setdefault(d, []).append(s)
    return succ, pred


def critical_path(graph):
    """Longest directed path (circuit depth); returns (length, a path)."""
    succ, pred = _adj(graph["edges"])
    nodes = list(graph["nodes"])
    # topological order via Kahn
    indeg = {n: len(pred.get(n, [])) for n in nodes}
    order, stack = [], [n for n in nodes if indeg[n] == 0]
    while stack:
        n = stack.pop()
        order.append(n)
        for m in succ.get(n, []):
            indeg[m] -= 1
            if indeg[m] == 0:
                stack.append(m)
    depth = {n: 0 for n in nodes}
    back = {n: None for n in nodes}
    for n in order:
        for m in succ.get(n, []):
            if depth[n] + 1 > depth[m]:
                depth[m] = depth[n] + 1
                back[m] = n
    end = max(nodes, key=lambda n: depth[n])
    path = []
    cur = end
    while cur is not None:
        path.append(cur); cur = back[cur]
    return depth[end], path[::-1]


def forward_stats(graph):
    succ, pred = _adj(graph["edges"])
    nodes = graph["nodes"]
    depth, path = critical_path(graph)
    types = {}
    for n, d in nodes.items():
        types[d["type"]] = types.get(d["type"], 0) + 1
    return {"k": graph["k"], "nodes": len(nodes), "edges": len(graph["edges"]),
            "node_types": types, "critical_path_len": depth,
            "critical_path_is_carry_chain": sum(1 for n in path if nodes[n]["type"] in ("column", "carry")) > graph["k"],
            "max_fanout": max((len(v) for v in succ.values()), default=0),
            "max_fanin": max((len(v) for v in pred.values()), default=0),
            "max_carry_bits": max((nodes[n]["val"].bit_length() for n in nodes if nodes[n]["type"] == "carry"), default=0)}


def bit_routes(graph, src):
    """All directed paths from an input bit (e.g. 'p2') to output bits -- the routes
    that bit's influence takes. Capped count; returns sample paths and the set of
    reachable outputs."""
    succ, _ = _adj(graph["edges"])
    nodes = graph["nodes"]
    paths, reached = [], set()
    def dfs(n, acc):
        if nodes[n]["type"] == "output":
            reached.add(n)
            if len(paths) < 8:
                paths.append(list(acc))
            return
        for m in succ.get(n, []):
            dfs(m, acc + [m])
    dfs(src, [src])
    return {"source": src, "reachable_outputs": sorted(reached, key=lambda s: int(s[1:])),
            "sample_routes": paths[:8]}


def interaction_graph(k):
    """Factoring variable-interaction graph: K_{k,k} on {p_i}x{q_j} (every p_i-q_j
    pair shares the partial-product constraint a_ij), plus the carry chain coupling
    consecutive columns. Returns structural measures."""
    # K_{k,k}: treewidth = k (smaller side); clique minor K_{k+1} is not present,
    # but tw(K_{k,k}) = k exactly.
    tw_lb = k
    # pathwidth along column elimination order c=0..2k-1: the frontier is the set of
    # variables p_i,q_j that appear in an already-started but not-finished column.
    # p_i appears in columns [i, i+k-1]; q_j in [j, j+k-1]. At column c the active
    # variables are those whose column-range straddles c.
    max_frontier = 0
    for c in range(2 * k):
        active = sum(1 for i in range(k) if i <= c <= i + k - 1) + \
                 sum(1 for j in range(k) if j <= c <= j + k - 1)
        max_frontier = max(max_frontier, active)
    return {"k": k, "variable_coupling": "K_{%d,%d} (complete bipartite)" % (k, k),
            "treewidth_lower_bound": tw_lb,
            "treewidth_of_K_k_k": k,
            "column_order_pathwidth_frontier": max_frontier,
            "exact_graph_DP_cost": "2^{Theta(k)} (junction tree over treewidth k) -- exponential",
            "reason": "AND partial products a_ij couple every p_i to every q_j: dense, not tree-like"}


def demo():
    g = build(13, 11)       # 143 = 11 * 13, 4-bit
    return {"example": "143 = 11 * 13 (k=4)", "forward": forward_stats(g),
            "route_p2": bit_routes(g, "p2"),
            "interaction": interaction_graph(4)}


if __name__ == "__main__":
    import json
    print(json.dumps(demo(), indent=2))
