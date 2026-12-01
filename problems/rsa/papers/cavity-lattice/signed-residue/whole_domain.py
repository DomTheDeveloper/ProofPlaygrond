"""Test common-polynomial cancellations across both RSA-280 halves.
At sufficiently high reciprocal precision, any exact matched residues imply a
nontrivial divisor (see proof). A factor is never reported without a gcd check.
"""
import math,json,time
from pathlib import Path
from verify import N,degree,overlap,find_matches,Bpoly
C=1<<464;L=math.isqrt(N)+1;U=min(C-1,N//(C//2));a,b=C-U,C-L
base=degree(N,C,b);high=degree(N*C,C,b)
cap=(b-a).bit_length();out=[]
for m in sorted({base,base+2,high}):
 t0=time.perf_counter();coarse=full=0;factors=[];hits=[]
 for t in range(1,cap):
  z,params=overlap(N,C,m,t,a,b)
  if not z:continue
  coarse+=z
  assert z<=100
  for u,v in find_matches(z,params):
   x,y=C-v,C-u
   assert (x-y)%(1<<t)==0
   mod=C**(m+1)*(1<<(t-1));match=(N*Bpoly(C,m,v)-(N-(1<<t))*Bpoly(C,m,u))%mod==0
   full+=match;g=math.gcd(N,x);h=math.gcd(N,y)
   for f in (g,h):
    if 1<f<N:assert N%f==0;factors.append(str(f))
   if m>=high and match:assert 1<g<N
   hits.append({'step_exponent':t,'u':str(u),'v':str(v),'full_match':match,'gcds':[str(g),str(h)]})
 out.append({'degree':m,'high_precision_decoder':m>=high,'tested_steps':cap-1,'analytic_exclusion_steps':N.bit_length()-cap,'coarse_matches':coarse,'full_matches':full,'verified_factors':factors,'wall_s':time.perf_counter()-t0,'coarse_candidates':hits})
 print({k:v for k,v in out[-1].items() if k!='coarse_candidates'},flush=True)
Path(__file__).with_name('whole_results.json').write_text(json.dumps(out,indent=2)+'\n')
