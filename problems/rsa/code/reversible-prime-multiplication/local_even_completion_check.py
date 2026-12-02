"""Finite check of local parity repair using reserved multiples of four."""
from math import isqrt, ceil, log2
import json


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify(k):
    b = 1 << k
    primes = [p for p in range(2, b) if prime(p)]
    edges = {b*p+q: p*q for p in primes for q in primes if p > q}
    images = set(edges.values())
    assert len(images) == len(edges)
    permutation = list(range(b*b))
    for x, y in edges.items():
        permutation[x] = y
    reserved = set()
    lengths = []
    for head in edges.keys() - images:
        tail = head
        edge_count = 0
        while tail in edges:
            tail = edges[tail]
            edge_count += 1
        if edge_count % 2:
            p, q = divmod(head, b)
            marker = 4 * (((p-1)//2)*(b//2) + (q-1)//2)
            assert 0 <= marker < b*b and marker % 4 == 0
            assert marker not in edges and marker not in images and marker not in reserved
            reserved.add(marker)
            permutation[tail] = marker
            permutation[marker] = head
            lengths.append(edge_count+2)
            a, c = divmod(marker//4, b//2)
            assert (2*a+1, 2 if c == 0 else 2*c+1) == (p, q)
        else:
            permutation[tail] = head
            lengths.append(edge_count+1)
    assert all(length % 2 for length in lengths)
    assert max(lengths) <= k+ceil(log2(k))+2
    assert len(set(permutation)) == b*b
    inverse = [0] * (b*b)
    for x, y in enumerate(permutation):
        inverse[y] = x
    for x in range(b*b):
        assert inverse[permutation[x]] == x
        assert permutation[inverse[x]] == x
    for encoded, product in edges.items():
        assert permutation[encoded] == product
        assert inverse[product] == encoded
    return {"k": k, "states": b*b, "valid_pairs": len(edges),
            "nontrivial_cycles": len(lengths), "reserved_markers": len(reserved),
            "largest_cycle": max(lengths), "all_cycles_odd": True}


if __name__ == "__main__":
    print(json.dumps({"status": "passed", "rows": [verify(k) for k in range(2, 8)]}, indent=2))
