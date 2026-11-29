"""Independent enumeration, prelabelled comparisons, and public target windows."""
import argparse
from collections import Counter
from hashlib import sha256, shake_256
from math import isqrt, gcd
from pathlib import Path
import json
from center import primes_through
from norm3 import sixth_root
from three_forms import block, charts, solve


def verify_small():
    checks = histogram = 0
    observed_classes = Counter()
    corpus = primes_through(499)
    for i,p in enumerate(corpus):
        for q in corpus[:i]:
            n = p*q
            if n % 24 != 11:
                continue
            r = p if p%4 == 1 else q
            radius = sixth_root(n)
            size = 2*(radius//4)+1
            productive = []
            for form, weight, total in [('B',2,n),('F',3,-n),('H',6,2*n)]:
                reference = []
                for y in range(1,isqrt(n//2 if form=='F' else total//weight)+1):
                    value = total + weight*y*y if form=='F' else total-weight*y*y
                    if value < 1:
                        continue
                    x = isqrt(value)
                    if x*x == value and (form != 'F' or x < y):
                        reference.append((x,y))
                actual = []
                for name,last in charts(n):
                    if name[0] != form:
                        continue
                    for left in range(1,last+1,size):
                        pts, tests = block(n,name,left,min(left+size-1,last),radius)
                        checks += 1
                        histogram = max(histogram,tests)
                        actual.extend(pts)
                assert sorted(actual) == sorted(reference)
                if actual:
                    assert len(actual)==2
                    (x,y),(a,b)=actual
                    assert gcd(x*b-a*y,n) in (p,q)
                    productive.append(form)
            expected = {1:'BFH',5:'H',13:'F',17:'B'}[r%24]
            assert ''.join(productive)==expected
            observed_classes[expected] += 1
    return dict(cases_by_productive_form=observed_classes,blocks=checks,max_levels=histogram)


def controls():
    rows=[]
    for bits in (24,30,36,42,48,54):
        width=bits//2
        trial_primes=primes_through(1 << ((width+1)//2))
        def pick(tag):
            for j in range(100000):
                raw=sha256(f'fixed-quadratic-forms-v1/{bits}/{tag}/{j}'.encode()).digest()
                p=(int.from_bytes(raw,'big') % (1 << (width-1))) | (1 << (width-1)) | 1
                if all(p%t for t in trial_primes if t*t <= p):
                    return p
            raise RuntimeError('prime-generation budget exhausted')
        for seed in range(10000):
            p,q=pick(f'{seed}/a'),pick(f'{seed}/b')
            n=p*q
            if p!=q and n%24==11 and n.bit_length()==bits:
                break
        else:
            raise RuntimeError('comparison selection failed')
        row=solve(n)
        assert row['factors']==sorted((p,q)) and row['factors'][0]*row['factors'][1]==n
        rows.append(dict(bits=bits,seed=seed,**row))
    return rows


def target(n, each=8192):
    radius=sixth_root(n)
    half=radius//4
    results=[]
    for chart,last in charts(n):
        tally=Counter(); windows=[]; points=[]; digest=sha256()
        for i in range(each):
            if i==0: mid=half+1
            elif i==1: mid=last-half
            elif i==2: mid=(last+1)//2
            else:
                raw=shake_256(f'fixed-form/{n}/{chart}/{i}'.encode()).digest(256)
                mid=half+1+int.from_bytes(raw,'big')%(last-2*half)
            left,right=mid-half,mid+half
            hits,tests=block(n,chart,left,right,radius)
            tally[tests] +=1; points.extend(hits); windows.append((left,right))
            digest.update(f'{left} {right} {tests}\n'.encode())
        windows.sort()
        assert all(a[1]<b[0] for a,b in zip(windows,windows[1:]))
        results.append(dict(chart=chart,domain=str(last),windows=each,levels_histogram=tally,
                            coverage=str(each*(2*half+1)),points=points,digest=digest.hexdigest()))
    return dict(n=str(n),radius=str(radius),width=str(2*half+1),charts=results)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=['small','controls','target'])
    args=ap.parse_args()
    if args.mode=='small': data=verify_small()
    elif args.mode=='controls': data=controls()
    else: data=target(int(json.loads(Path(__file__).with_name('number-15.json').read_text())['n']))
    print(json.dumps(data,indent=2))
