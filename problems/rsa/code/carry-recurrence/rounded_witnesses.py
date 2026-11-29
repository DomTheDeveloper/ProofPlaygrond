"""Produce disjoint integer certificates ruling out every real rounded linear fit."""
from functools import reduce
from math import gcd, isqrt
from pathlib import Path
import json

from flint import fmpz_mat
from experiments import carries
from solver import extend_basis, features, reduce_row


def check_certificate(rows, labels, indices, weights):
    assert len(indices) == len(weights) and len(set(indices)) == len(indices)
    for j in range(len(rows[0])):
        assert sum(w*rows[i][j] for i,w in zip(indices,weights)) == 0
    weighted_target = sum(w*labels[i] for i,w in zip(indices,weights))
    assert abs(2*weighted_target) > sum(abs(w) for w in weights)


def witnesses(n, labels):
    root = isqrt(n)
    rows = [features("public8",i,labels[:i],n,root) for i in range(len(labels))]
    basis, live, output = (), [], []
    start = 0
    for i,row in enumerate(rows):
        if i-start >= 12:
            start, live, basis = i, [], ()
        pivot, reduced, _ = reduce_row(basis,row)
        if pivot is not None:
            basis = extend_basis(basis,pivot,reduced,0)
            live.append(i)
            continue
        sites = live + [i]
        nullity_matrix, dimension = fmpz_mat([rows[j] for j in sites]).transpose().nullspace()
        assert dimension == 1
        weights = [int(nullity_matrix[j,0]) for j in range(len(sites))]
        if abs(2*sum(w*labels[j] for w,j in zip(weights,sites))) <= sum(map(abs,weights)):
            continue
        common = reduce(gcd,map(abs,weights))
        indices = [j for w,j in zip(weights,sites) if w]
        compact = [w//common for w in weights if w]
        check_certificate(rows,labels,indices,compact)
        if output:
            assert max(output[-1]["indices"]) < min(indices)
        output.append(dict(indices=indices,weights=compact))
        start, live, basis = i+1, [], ()
    return output


def run():
    folder=Path(__file__).parent
    table=json.loads((folder/"results.json").read_text())
    out=[]
    for row in table:
        n,p,q=(int(row[k]) for k in ("n","p","q"))
        assert p*q==n
        labels=carries(p,q)
        certs=witnesses(n,labels)
        out.append(dict(size=row["size"],index=row["index"],family=row["family"],certificates=certs))
        print(row["size"],row["family"],row["index"],len(certs),flush=True)
    (folder/"rounded_witnesses.json").write_text(json.dumps(out,separators=(",",":"))+"\n")


if __name__=="__main__":
    run()
