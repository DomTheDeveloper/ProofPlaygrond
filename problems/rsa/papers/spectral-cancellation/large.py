from verify import run,N280,ROOT
from math import isqrt,log2
import json
from concurrent.futures import ThreadPoolExecutor
R=isqrt(N280);lo=1<<463;W=R-lo+1
# Disjoint windows spaced across the publicly assumed equal-width 464-bit smaller-factor domain.
m=65536
Ls=[lo+W*j//9 for j in (1,3,5,7)]
def go(L):
    r=run(N280,L,m,'fast'); print(str(L),r,flush=True);return {'L':str(L),'U':str(L+m*m-1),**r}
with ThreadPoolExecutor(max_workers=2) as ex:
    rows=list(ex.map(go,Ls))
res={'assumption':'both primes are 464-bit', 'domain_L':str(lo),'domain_U':str(R),'domain_width':str(W),'intervals':rows,'total_empty_width':sum(r['width'] for r in rows if r['status']=='EMPTY')}
res['domain_fraction']=res['total_empty_width']/W;res['log2_fraction']=log2(res['domain_fraction']);(ROOT/'large-results.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res),flush=True)
