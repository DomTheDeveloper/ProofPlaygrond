#!/usr/bin/env python3
"""Audit fixed-order Hamming-shortest routes with known endpoints.

These schedules consume both a product N and an endpoint constructed from its
known factors.  They are bounded route-packing tests, not algorithms for
recovering an endpoint from N alone.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import gzip
from itertools import combinations
import json
from pathlib import Path


ORDERS = ("RTL", "LTR", "middle_out", "outside_in")
ENDPOINTS = ("raw", "separated")


def bit_order(n: int, name: str) -> list[int]:
    indices = range(2 * n)
    # Twice the distance from the center n - 1/2 keeps sorting exact.
    distance = lambda bit: abs(2 * bit - (2 * n - 1))
    if name == "RTL":
        return list(indices)
    if name == "LTR":
        return list(reversed(indices))
    if name == "middle_out":
        return sorted(indices, key=lambda bit: (distance(bit), bit))
    if name == "outside_in":
        return sorted(indices, key=lambda bit: (-distance(bit), bit))
    raise ValueError(name)


def shortest_route(start: int, target: int, order: list[int]) -> list[int]:
    mask = start ^ target
    route = [start]
    for bit in order:
        if mask & (1 << bit):
            route.append(route[-1] ^ (1 << bit))
    assert route[-1] == target
    assert len(route) == mask.bit_count() + 1
    assert len(route) == len(set(route))
    assert all((a ^ b).bit_count() == 1 for a, b in zip(route, route[1:]))
    return route


def audit(records: list[dict], n: int, endpoint: str, order_name: str) -> dict:
    records = sorted(records, key=lambda row: row["N"])
    assert len({row["N"] for row in records}) == len(records)
    order = bit_order(n, order_name)
    routes = [shortest_route(row["N"], row[endpoint]["target"], order)
              for row in records]
    owners: dict[int, list[int]] = defaultdict(list)
    for index, route in enumerate(routes):
        for word in route:
            owners[word].append(index)

    shared = {word: indices for word, indices in owners.items()
              if len(indices) > 1}
    involved = {index for indices in shared.values() for index in indices}
    route_pairs = {pair for indices in shared.values()
                   for pair in combinations(indices, 2)}
    result = {
        "n": n,
        "data_bits": 2 * n,
        "endpoint_encoding": endpoint,
        "order": order_name,
        "bit_order": order,
        "pair_route_count": len(routes),
        "distinct_visited_words": len(owners),
        "shared_word_count": len(shared),
        "involved_pair_routes": len(involved),
        "colliding_route_pairs": len(route_pairs),
        "maximum_routes_at_one_word": max(map(len, owners.values()), default=0),
        "all_routes_vertex_disjoint": not shared,
        "example": None,
    }
    if shared:
        word = min(shared)
        examples = []
        for index in shared[word][:2]:
            row, route = records[index], routes[index]
            position = route.index(word)
            examples.append({
                "p": row["p"],
                "q": row["q"],
                "N": row["N"],
                "endpoint": row[endpoint]["target"],
                "full_route": route,
                "shared_word_position": position,
                "shared_word_role": ("root" if position == 0 else
                                     "endpoint" if position == len(route) - 1 else
                                     "interior"),
            })
        result["example"] = {
            "shared_word": word,
            "shared_word_binary": format(word, f"0{2 * n}b"),
            "routes": examples,
        }
    return result


def main() -> None:
    here = Path(__file__).resolve().parents[2] / "artifacts" / "reverse-route-atlas"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path,
                        default=here / "route_catalog.jsonl.gz")
    parser.add_argument("--output", type=Path,
                        default=here / "sweep_order_audit.json")
    args = parser.parse_args()
    records_by_width: dict[int, list[dict]] = defaultdict(list)
    with gzip.open(args.catalog, "rt", encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if 2 <= row["n"] <= 8:
                records_by_width[row["n"]].append(row)
    assert set(records_by_width) == set(range(2, 9))
    results = [audit(records_by_width[n], n, endpoint, order)
               for n in range(2, 9)
               for endpoint in ENDPOINTS
               for order in ORDERS]
    payload = {
        "scope": "All catalog distinct prime pairs p > q, with p,q < 2^n, n=2..8.",
        "interpretation": (
            "Known-endpoint scheduling tests. Each route starts at N and flips "
            "each differing bit exactly once, so it is Hamming-shortest. "
            "The schedules require the endpoint and do not infer factors from N."
        ),
        "collision_definition": (
            "A shared word occurs on routes for two or more distinct products, "
            "including roots, endpoints, and interior vertices. Involved pair "
            "routes counts distinct prime-pair routes touching any shared word. "
            "Colliding route pairs counts unordered pairs of routes with at "
            "least one common vertex."
        ),
        "order_definitions": {
            "RTL": "Ascending bit index, least significant bit first.",
            "LTR": "Descending bit index, most significant bit first.",
            "middle_out": "Increasing distance to center n-0.5, then ascending bit index.",
            "outside_in": "Decreasing distance to center n-0.5, then ascending bit index.",
        },
        "results": results,
        "orders_vertex_disjoint_for_every_width_2_through_8": {
            endpoint: [order for order in ORDERS
                       if all(row["all_routes_vertex_disjoint"] for row in results
                              if row["endpoint_encoding"] == endpoint
                              and row["order"] == order)]
            for endpoint in ENDPOINTS
        },
    }
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print("Each cell: shared words / involved pair routes (zero/zero means disjoint).")
    print("n encoding pair_routes RTL LTR middle_out outside_in")
    for n in range(2, 9):
        for endpoint in ENDPOINTS:
            rows = [row for row in results if row["n"] == n
                    and row["endpoint_encoding"] == endpoint]
            cells = [f'{row["shared_word_count"]}/{row["involved_pair_routes"]}'
                     for row in rows]
            print(n, endpoint, rows[0]["pair_route_count"], *cells)
    print("Orders passing every width:",
          payload["orders_vertex_disjoint_for_every_width_2_through_8"])
    print("Saved:", args.output)


if __name__ == "__main__":
    main()
