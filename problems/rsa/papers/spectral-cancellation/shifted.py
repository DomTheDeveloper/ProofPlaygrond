from math import gcd
from itertools import combinations
import json
from pathlib import Path
ps=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
checks=0
for p,q in combinations(ps,2):
    n=p*q;h=[0]*n
    for x in range(n):h[x*x%n]+=1
    for r in (0,1,2,p,q,n-1):
        actual=sum(h[x]*h[(x-r)%n] for x in range(n))
        assert actual==sum(gcd(a,n) for a in range(n) if r%gcd(a,n)==0)
        if r==1:assert actual==(p-1)*(q-1)
        checks+=1
print('shifted collision checks:',checks)
Path(__file__).resolve().with_name('shifted-results.json').write_text(json.dumps({'checks':checks},indent=2)+'\n')
