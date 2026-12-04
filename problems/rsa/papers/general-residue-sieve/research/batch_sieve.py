"""Detect any proper gcd in a residue stream and optionally locate its input evidence.

For the constant-memory decoder, the input is N and an iterable of integers.
An optional product tree identifies evidence leaves without a gcd per entry.
"""
from math import gcd


def split_stream(n, terms):
    """At most one gcd, no prefix storage; return a complete divisor pair or a miss."""
    if n < 2:
        raise ValueError("modulus must be at least 2")
    running = 1
    retained = 0
    for index, term in enumerate(terms):
        residue = term % n
        if not residue:
            continue
        retained += 1
        product = running * residue % n
        if not product:
            factor = gcd(n, running)
            assert 1 < factor < n
            return {"route": "saturation", "factors": sorted((factor, n//factor)),
                    "retained": retained, "witness": int(running),
                    "other": int(residue), "stop_index": index, "gcd_calls": 1}
        running = product
    factor = gcd(n, running)
    return {"route": "one_side" if factor > 1 else "miss",
            "factors": sorted((factor, n//factor)) if factor > 1 else None,
            "retained": retained, "witness": int(running) if factor > 1 else None,
            "other": None, "stop_index": None, "gcd_calls": 1}


def product_tree(n, terms, all_leaves=False):
    """Return a splitting pair and original witness location(s) for a distinct semiprime."""
    if n < 2:
        raise ValueError("modulus must be at least 2")
    leaves = [int(t % n) for t in terms]
    count = len(leaves)
    size = 1 << max(0, (max(count, 1)-1).bit_length())
    # A globally zero input supplies no proper gcd; it is the identity at its leaf.
    nodes = [1] * (2*size)
    for i, value in enumerate(leaves):
        nodes[size+i] = value or 1
    for i in range(size-1, 0, -1):
        nodes[i] = nodes[2*i]*nodes[2*i+1] % n

    index = 1
    while nodes[index] == 0:
        left = 2*index
        if nodes[left] == 0:
            index = left
        elif nodes[left+1] == 0:
            index = left+1
        else:
            index = left
            break
    factor = gcd(nodes[index], n)
    if factor == 1:
        return {"factors": None, "leaves": [], "gcd_calls": 1, "queries": 0}

    other = n//factor
    hits, queries = [], 0
    if not all_leaves:
        while index < size:
            left = 2*index
            queries += 1
            index = left if nodes[left] % factor == 0 else left+1
        hits.append(index-size)
    else:
        # In a squarefree semiprime, each retained nonunit belongs to precisely one side.
        active = [1]
        while active:
            current = active.pop()
            queries += 1
            if nodes[current] % factor and nodes[current] % other:
                continue
            if current >= size:
                hits.append(current-size)
            else:
                active.extend((current*2+1, current*2))
    assert hits and all(0 <= i < count and 0 < leaves[i] < n for i in hits)
    return {"factors": sorted((factor, other)), "leaves": hits, "gcd_calls": 1,
            "queries": queries}
