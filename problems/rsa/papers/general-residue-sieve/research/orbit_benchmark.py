"""Fixed-seed generated ordinary controls for the complete, public-input power sieve."""
import json
from math import gcd
from pathlib import Path
from random import Random

from flint import fmpz
from orbit_sieve import factor
from collision_sieve import compact

ROOT = Path(__file__).resolve().parent


def generate(bits, ordinal):
    rng = Random(591413 + bits*251 + ordinal)
    def prime():
        while True:
            p = rng.getrandbits(bits//2) | (1 << (bits//2-1)) | 1
            if fmpz(p).is_prime(): return p
    while True:
        p, q = sorted((prime(), prime()))
        if p != q and (p*q).bit_length() == bits: return p, q


def run(bits, ordinal):
    p,q = generate(bits, ordinal)
    n = p*q
    result = factor(n, trials=6, rng=Random(439889 + bits + 271*ordinal))
    if result["status"]=="factored":
        assert result["factors"]==[p,q]
        w=result['attempts'][-1]
        if w['source']=='power_difference':
            assert gcd(n,pow(w['base'],w['exponent'],n)-1) in (p,q)
    return dict(N=str(n),expected=[p,q],rep=ordinal,**result)


if __name__=="__main__":
    rows=[]
    for b, repeats in ((24,8),(32,8),(40,6),(48,4),(56,2),(60,1),(64,1)):
        for idx in range(repeats):
            row=run(b,idx)
            rows.append(row)
            print(b,idx,row["status"],len(row["attempts"]),round(row["seconds"],4),flush=True)
            (ROOT/"orbit_benchmarks.json").write_text(json.dumps(compact(rows),indent=2)+"\n")
