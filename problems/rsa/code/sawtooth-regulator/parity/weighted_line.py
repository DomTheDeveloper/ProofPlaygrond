"""Intersect one rational line with both sides of the target midpoint."""
from math import gcd, isqrt
import json

from construct import HERE, TARGET, bounds, ceildiv, ceilsqrt, crt, dyadic_root, find_pair, save

K = 1472
S = 494


def choose_slope(n, m):
    for u in range(1, 100001, 2):
        v0 = u * m * m // n
        for v in range(v0 - 1, v0 + 3):
            if v > 0 and 8 * abs(v*n - u*m*m) * (1 << 19) < u*m*m:
                if (u*v*n) % 8 == 1 and gcd(v,u) == gcd(u*v,n) == 1:
                    return u, v
    raise ValueError("No slope found")


def make():
    n = TARGET
    left, right = bounds(n)
    mid = (left + right) // 2
    u, v = choose_slope(n, mid)
    base = u * v * n
    ar = dyadic_root(base + (1 << (2*S)), 2*S+3)
    stride = 1 << (2*S+2)
    near = ceilsqrt(base + base // (1<<34))
    first = near + (ar-near) % stride
    for i in range(1024):
        A = first + i*stride
        D = A*A - base
        if gcd(A, u*v) != 1:
            continue
        root = isqrt(D)
        assert D & -D == 1 << (2*S) and (D>>(2*S)) % 8 == 1
        assert root*root != D and (u*mid-A)**2 < D
        assert u*left < A-root-1 and A+root+1 < u*right
        rr = dyadic_root(D>>(2*S), K-2*S) << S
        residue, step = crt(((rr,1<<(K-S-1)),(-A,u),(A,v)))
        rows = []
        for side, sign in (("L",-1),("R",1)):
            for error, low, high in (("above",75,95),("below",105,125)):
                b0,b1 = sorted((sign*root*low//100,sign*root*high//100))
                found = find_pair(A,u,v,residue,step,b0,b1,())
                if found is None:
                    break
                p,q=found["p"], found["q"]
                product=p*q
                assert (product-n)%(1<<K) == 0 and product>>2016 == n>>2016
                assert (product>n) == (error=="above")
                own_left, own_right = bounds(product)
                assert (p<=mid) == (p<=(own_left+own_right)//2) == (side=="L")
                assert p>q and p.bit_length()==q.bit_length()==1024
                rows.append(dict(label="line-"+side+"-"+error,n=product,A=A,u=u,v=v,**found))
            if len(rows)%2 or (side=="L" and len(rows)!=2):
                break
        if len(rows)==4:
            meta=dict(u=u,v=v,A=A,D=D,k=K,s=S,line_attempt=i+1)
            (HERE/"line.json").write_text(json.dumps(meta,indent=2)+"\n")
            for row in rows:
                save(row)
                print(row["label"],row["positions_available"],row["progression_positions"],flush=True)
            return
    raise RuntimeError("All trial lines exhausted")


if __name__=="__main__":
    make()
