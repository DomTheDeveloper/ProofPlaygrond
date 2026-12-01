"""Compressed / streaming evaluation of a weighted HH row -- a prototype of the
implicit-representation escape discussed in
papers/sieve-barriers/ROUTE-PAST-ONE-FIFTH.md.

The one-fifth barrier charges the EXPLICIT baby list: materializing every
accepted index of a narrowed row. This module demonstrates two mechanisms the
theorem explicitly leaves outside its model:

  1. COUNT WITHOUT ENUMERATION. The accepted index set of a row is a CRT pattern
     mod L = prod(fresh primes): per prime l, the accepted i form a residue set
     of size popcount(mask_l). Their count over any window is computed from the
     per-period residues alone (prod of popcounts per period, plus a tail), with
     no scan of the window.

  2. BOUNDED-MEMORY STREAMING. The collision accumulation prod_k (G - alpha^k)
     over accepted indices k is computed block by block, holding O(block)
     indices at a time instead of the full list of size C.

Both are checked against explicit enumeration for correctness (same count, same
product): no accepted index is dropped. HONEST SCOPE: this reduces peak MEMORY
from O(C) to O(block); it does NOT achieve o(C) element-work TIME (that needs
multipoint evaluation of the collision over the compressed form), and it does
NOT supply the coverage proof that every true factor witness is retained. Those
are the open pieces. Pure standard library plus hh_sieve.
"""
from bisect import bisect_left

from hh_sieve import prepare, build_index


def accepted_residues_mod_L(row):
    """CRT-combine the per-prime accepted i-residues into residues mod L.

    Returns (sorted residues, L, per_period). Size per_period = prod popcounts;
    kept small by using few fresh primes. No window is scanned here.
    """
    combined, L = [0], 1
    for ell, mask in row.masks:
        acc = [i0 for i0 in range(ell) if mask[(row.tau + row.step * i0) % ell]]
        inv = pow(L % ell, -1, ell) if L > 1 else 1
        nxt = []
        for old in combined:
            for r in acc:
                nxt.append(old + L * (((r - old) * inv) % ell))
        combined, L = nxt, L * ell
    combined.sort()
    return combined, L, len(combined)


def compressed_count(row, i_start, i_stop):
    """Count accepted indices in [i_start, i_stop) from the CRT residues only."""
    residues, L, _ = accepted_residues_mod_L(row)
    total = 0
    for res in residues:
        first = i_start + ((res - i_start) % L)
        if first < i_stop:
            total += (i_stop - 1 - first) // L + 1
    return total


def explicit_product(row, i_start, i_stop, G, alpha, N):
    """Materialize all accepted indices; return (count, product, peak_held)."""
    accepted = [c.index for c in row.candidates(i_start, i_stop)]
    prod = 1
    for k in accepted:
        prod = prod * ((G - pow(alpha, k, N)) % N) % N
    return len(accepted), prod, len(accepted)


def streaming_product(row, i_start, i_stop, G, alpha, N, block=256):
    """Same product, streamed in blocks; peak held is O(block), not O(C)."""
    prod, count, peak = 1, 0, 0
    lo = i_start
    while lo < i_stop:
        hi = min(lo + block, i_stop)
        chunk = [c.index for c in row.candidates(lo, hi)]   # one block at a time
        peak = max(peak, len(chunk))
        for k in chunk:
            prod = prod * ((G - pow(alpha, k, N)) % N) % N
        count += len(chunk)
        lo = hi
    return count, prod, peak


def check():
    index = build_index((3, 5, 7))          # few fresh primes -> small period
    N = 211 * 227
    rows = [prepare(N, 1, 8, 15, 2, index),  # off-axis weighted row (a!=0)
            prepare(N, 1, 1, 1, 0, index)]   # symmetric row
    results = []
    for row in rows:
        i_start, i_stop = 0, 4000
        G, alpha = 12345 % N, 2
        c_explicit, p_explicit, peak_explicit = explicit_product(row, i_start, i_stop, G, alpha, N)
        c_stream, p_stream, peak_stream = streaming_product(row, i_start, i_stop, G, alpha, N, block=256)
        c_compressed = compressed_count(row, i_start, i_stop)
        assert c_compressed == c_explicit, (row.a, row.b, c_compressed, c_explicit)
        assert c_stream == c_explicit and p_stream == p_explicit, (row.a, row.b)
        results.append({
            "a": row.a, "b": row.b, "m": row.m,
            "window": [i_start, i_stop],
            "accepted_count_explicit": c_explicit,
            "accepted_count_compressed_no_scan": c_compressed,
            "counts_match": c_compressed == c_explicit,
            "collision_product_matches": p_stream == p_explicit,
            "peak_indices_held_explicit": peak_explicit,
            "peak_indices_held_streaming": peak_stream,
            "memory_reduction": f"{peak_explicit} -> {peak_stream}",
        })
    return {"status": "compressed-count and streaming-eval verified against explicit enumeration",
            "scope": ("reduces peak MEMORY O(C)->O(block) and counts without scanning; does NOT "
                      "achieve o(C) element-work time or supply a coverage proof -- those remain open"),
            "rows": results}


if __name__ == "__main__":
    import json
    print(json.dumps(check(), indent=2))
