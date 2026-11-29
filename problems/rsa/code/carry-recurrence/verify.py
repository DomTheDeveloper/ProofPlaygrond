"""Verify the published 24 products and each saved disjoint inconsistency block."""
import json
from math import isqrt
from pathlib import Path

from flint import fmpz, fmpz_mat
from solver import block_search, features
from marked_example import build_example
from rounded_witnesses import check_certificate


def independent_trace(p, q):
    n = p*q
    raw = [0]*n.bit_length()
    p_ones = [i for i in range(p.bit_length()) if p>>i & 1]
    q_ones = [j for j in range(q.bit_length()) if q>>j & 1]
    for i in p_ones:
        for j in q_ones:
            raw[i+j] += 1
    carry, trace = 0, []
    for i, value in enumerate(raw):
        total = value+carry
        assert total % 2 == (n>>i & 1)
        carry = total//2
        trace.append(carry)
    assert carry == 0
    return trace


def verify():
    folder = Path(__file__).parent
    rows = json.loads((folder/"results.json").read_text())
    assert {(r["size"],r["index"],r["family"]) for r in rows} == {
        (size,i,fam) for size in (384,512,2048) for i in range(4)
        for fam in ("ordinary","structured")}
    assert len(rows) == 24
    bands = json.loads((folder/"rounded_witnesses.json").read_text())
    by_key = {(row["size"],row["index"],row["family"]):row["certificates"] for row in bands}
    assert len(bands) == len(by_key) == len(rows)
    blocks, rounded_blocks = 0, 0
    for row in rows:
        n, p, q = (int(row[k]) for k in ("n", "p", "q"))
        assert p != q and p*q == n and n.bit_length() == row["size"]
        assert fmpz(p).is_prime() and fmpz(q).is_prime()
        hit = block_search(n)
        assert (None if hit is None else hit[1]) == row["hit_width"]
        if hit is not None:
            assert hit[0] in (p,q)
        trace, root = independent_trace(p,q), isqrt(n)
        assert sum(c != 0 for c in trace) == row["nonzero_carries"]
        matrix = [features("public8",i,trace[:i],n,root) for i in range(len(trace))]
        last = -1
        for cert in by_key[row["size"],row["index"],row["family"]]:
            ix = cert["indices"]
            assert last < min(ix) and max(ix) < len(trace)
            check_certificate(matrix,trace,ix,cert["weights"])
            last = max(ix)
            rounded_blocks += 1
        for kind, witnesses in row["errors"].items():
            last = -1
            for left,right in witnesses:
                assert last < left <= right < len(trace)
                batch = [list(features(kind,i,trace[:i],n,root)) for i in range(left,right+1)]
                augmented = [x+[trace[i]] for i,x in enumerate(batch,left)]
                assert fmpz_mat(batch).rank() < fmpz_mat(augmented).rank()
                last = right
                blocks += 1
    computed = json.loads(json.dumps(build_example()))
    assert computed == json.loads((folder/"marked_example.json").read_text())
    print(f"Verified 24 matched inputs, {blocks} rank witnesses, {rounded_blocks} disjoint rounded-score witnesses and the marked semiprime.")


if __name__ == "__main__":
    verify()
