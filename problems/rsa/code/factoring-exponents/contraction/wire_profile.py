"""Exact structural counts for the uniform program's depth-zero multiplication network.

All numbers come from the bit length. No semiprime or factor is an input.
Use --graph to print the small weighted graph for optimal_order.cpp.
"""

import argparse
from collections import Counter


def multiplication_wires(a):
    for i in range(a):
        for j in range(a):
            yield ("P", i), ("M", j)
            yield ("Q", i), ("M", j)
            yield ("M", i), ("I", j)
    for j in range(a*a):
        yield ("I", j % a), ("C", j)
        if j + 1 < a*a:
            yield ("C", j), ("C", j+1)


def first_group(cluster, g, k):
    # When capacity divides g and the wire constraint is vacuous, the smallest radix-k
    # code places all copies of the smallest color in the most significant slots first.
    capacity = 2*g // k
    return (g - 1 - cluster) // capacity


def grouped_widths(b=2048):
    s = 0
    while 2**(4*s+2) < b:
        s += 1
    k = 48
    g = 3*k**8
    if b >= (9*k**16)**40:
        raise ValueError("This computation requires the depth-zero regime.")
    a = 2**(s+1)
    digit_bits = 2**(2*s+1)
    wire_bits = 4*digit_bits + 1
    cluster_limit = 7*(a//g+2)*a*wire_bits + 3*(a*a//g+2)*wire_bits
    padded_label = (k*10*a*a*wire_bits + g*cluster_limit) // k**3
    single_wire_count = 5*a*a-1
    if padded_label < single_wire_count*wire_bits or g % (k//2) or k % 2:
        raise ValueError("The capacity-only first-group formula does not apply.")

    def color(node):
        kind, idx = node
        cluster = idx*g//(a*a if kind == "C" else a)
        return first_group(cluster, g, k)

    n = k//2
    graph = [[0]*n for _ in range(n)]
    per_type = Counter()
    internal = Counter()
    nodes = [("C", j) for j in range(a*a)] + [(kind, i) for kind in "PQMI" for i in range(a)]
    for u, v in multiplication_wires(a):
        i, j = color(u), color(v)
        label = u[0] + v[0]
        per_type[label] += 1
        if i == j:
            internal[label] += 1
        else:
            graph[i][j] += 1
            graph[j][i] += 1
    assert sum(per_type.values()) == single_wire_count
    active = sorted({color(v) for v in nodes})
    if active != list(range(n)):
        graph = [[graph[i][j] for j in active] for i in active]
    m, r = sum(internal.values()), sum(map(sum, graph))//2
    assert r + m == single_wire_count
    group_states = Counter()
    state_bits = {"P": 2**s * digit_bits, "Q": 2**s * digit_bits,
                  "M": 2*a*wire_bits, "I": a*wire_bits, "C": 2*wire_bits}
    for node in nodes:
        group_states[color(node)] += state_bits[node[0]]
    return graph, dict(bits=b, s=s, radices=a, digit_bits=digit_bits, wire_bits=wire_bits,
                       clusters=g, total_wires=single_wire_count, internal=m, crossing=r,
                       populated_groups=len(active), padded_label=padded_label,
                       raw_width=k*k*padded_label, live_width=r*wire_bits,
                       max_group_setting_bits=max(group_states.values()),
                       wire_families=dict(per_type), internal_by_family=dict(internal))


def order_profile(graph, order):
    n = len(graph)
    assert sorted(order) == list(range(n))
    before = set()
    peak_work, peak_space = 0, 0
    steps = []
    cut = 0
    for v in order:
        back = sum(graph[v][u] for u in before)
        forward = sum(graph[v]) - back
        step = cut + forward
        cut += forward - back
        before.add(v)
        peak_work = max(peak_work, step)
        peak_space = max(peak_space, cut)
        steps.append((v, step, cut))
    assert cut == 0
    return peak_work, peak_space, steps


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", action="store_true")
    parser.add_argument("--bits", type=int, default=2048)
    args = parser.parse_args()
    graph, counts = grouped_widths(args.bits)
    if args.graph:
        print(len(graph))
        for row in graph:
            print(*row)
    else:
        for k, v in counts.items():
            print(f"{k} = {v}")
        print("Natural order peaks (wires) =", order_profile(graph, list(range(len(graph))))[:2])
