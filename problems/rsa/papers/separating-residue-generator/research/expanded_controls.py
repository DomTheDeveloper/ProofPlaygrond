"""Compare a widened primitive menu at approximately the original giant-step budget."""
import argparse
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter

def verify_marks(n, factors, r, m, js):
    """The original rectangular cap-2 menu contains all the retained giant/baby marks."""
    from flint import fmpz
    p,q=factors
    assert p*q==n and gcd(p,q)==1
    for factor in factors:
        two, mod = fmpz(2), fmpz(factor)
        babies={pow(2,i,factor) for i in range(m)}
        assert len(babies)==m and pow(2,m,factor)!=1
        base_n=pow(2,n % (factor-1),factor)
        shift=[1]+[int(pow(two,(-1-isqrt(4*k*n-1)) % (factor-1),mod)) for k in range(1,r+1)]
        stride=pow(2,(-m) % (factor-1),factor)
        for a in range(1,r+1):
            for b in range(1,r//a+1):
                v=pow(base_n,a,factor)*pow(2,b,factor)*shift[a*b] % factor
                for _ in range(js):
                    if v in babies:
                        raise AssertionError("unexpected local collision in independently tested superset")
                    v=v*stride%factor
    return sum(r//a for a in range(1,r+1))*m*js

def main():
    from collision_generator import harvey_window
    from farey_generator import farey_window
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--controls',type=Path,default=Path(__file__).with_name('orbit_controls.json'))
    args=parser.parse_args()
    source=args.controls.read_bytes()
    rows=[]
    for item in json.loads(source):
        n=int(item['N'],0)
        if n.bit_length()>8192: continue
        runs={}
        for name,r,primitive in [('baseline',16,False),('primitive',16,True),('expanded',33,True)]:
            start=perf_counter()
            ans=harvey_window(n,r,32,base=2,j_cap=2,primitive=primitive)
            elapsed=perf_counter()-start
            assert ans['status']=='no_factor'
            runs[name]=dict(r=r,seconds=round(elapsed,6),window=ans)
        assert runs['expanded']['window']['giant_steps']<=runs['baseline']['window']['giant_steps']
        start=perf_counter()
        farey=farey_window(n,10,32,base=2,j_cap=2)
        assert farey['status']=='no_factor' and not farey['full_balanced_window']
        runs['farey']=dict(order=10,seconds=round(perf_counter()-start,6),window=farey)
        labels=[int(v,0) for v in item['labels']]
        checked=verify_marks(n,labels,100,32,2)
        rows.append(dict(n_hex=hex(n),bits=n.bit_length(),runs=runs,
                         independently_checked_superset=dict(r=100,m=32,j_cap=2,implicit_differences=checked,local_matches=0)))
    print(json.dumps(dict(input_sha256=sha256(source).hexdigest(), public_settings=dict(m=32,j_cap=2,base=2),rows=rows),indent=2))

if __name__=='__main__':
    main()
