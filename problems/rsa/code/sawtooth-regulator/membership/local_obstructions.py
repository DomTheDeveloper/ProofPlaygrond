"""Exhaust the local norm obstructions for an auxiliary-prime twist."""
from itertools import combinations, combinations_with_replacement, product
from math import prod
from pathlib import Path
import json


def symbol(a, b, residues, assigned):
    if a == "-":
        return -1 if residues[b] % 4 == 3 else 1
    if a == "2":
        return 1 if residues[b] in (1, 7) else -1
    if (a, b) in assigned:
        return assigned[a, b]
    if (b, a) in assigned:
        reciprocity = -1 if residues[a] % 4 == residues[b] % 4 == 3 else 1
        return reciprocity * assigned[b, a]
    raise ValueError(f"unneeded or absent quadratic symbol {a}/{b}")


def possibilities(residues, assigned):
    odd_primes = list(residues)
    auxiliaries = [v for v in odd_primes if v not in ("p", "q")]
    multiplier_primes = ["2"] + auxiliaries
    radicand_mod8 = prod(residues.values()) % 8
    squares = (0, 1, 4)
    norm_mod8 = {(x - radicand_mod8 * y) % 8 for x, y in product(squares, repeat=2)}
    survivors = []
    for size in range(1, len(multiplier_primes) + 1):
        for factors in combinations(multiplier_primes, size):
            norm_mod = prod(2 if f == "2" else residues[f] for f in factors)
            for side in (1, -1):
                if side * norm_mod % 8 not in norm_mod8:
                    continue
                good = True
                for ell in odd_primes:
                    if ell not in factors:
                        numerator = (["-"] if side < 0 else []) + list(factors)
                    else:
                        numerator = ((["-"] if side > 0 else [])
                                     + [f for f in factors if f != ell]
                                     + [f for f in odd_primes if f != ell])
                    if prod(symbol(f, ell, residues, assigned) for f in numerator) != 1:
                        good = False
                        break
                if good:
                    survivors.append((side, factors))
    return survivors


def search():
    table = {}
    for xp, xq in combinations_with_replacement((1,3,5,7),2):
        target = f"{xp},{xq}"
        records = []
        for count in (1, 2):
            names = ["s","t"][:count]
            edges = [(a, v) for a in names for v in ("p","q")]
            if count == 2:
                edges.append(("s","t"))
            configs = []
            for extra in product((1,3,5,7),repeat=count):
                values = dict(zip(["p","q"]+names,(xp,xq)+extra))
                if prod(values.values()) % 4 != 3:
                    continue
                for signs in product((1,-1),repeat=len(edges)):
                    specified = dict(zip(edges,signs))
                    if not possibilities(values,specified):
                        configs.append(dict(aux_mod8=list(extra),
                                            symbols={a+"/"+b:specified[a,b] for a,b in edges}))
            records.append(dict(count=count,number_of_working_templates=len(configs),
                                first_template=configs[0] if configs else None))
        table[target]=records
    return table


if __name__ == "__main__":
    result=search()
    (Path(__file__).resolve().parent/"results/local_templates.json").write_text(json.dumps(result,indent=2)+"\n")
    for k,v in result.items():
        print(k, [(w["number_of_working_templates"],w["first_template"]) for w in v])
