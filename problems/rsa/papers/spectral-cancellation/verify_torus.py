from pathlib import Path
from sympy import nextprime
from math import isqrt
from conic import N280
import random, subprocess, json, re,time
ROOT=Path(__file__).resolve().parent
BIN=ROOT/'torus'
def run(n,L,W,seed=2):
    t=time.perf_counter()
    r=subprocess.run([str(BIN),str(n),str(L),str(W),str(seed)],capture_output=True,text=True)
    s=r.stdout;ret={'L':str(L),'W':W,'seed':seed,'wall':time.perf_counter()-t,'output':s,'exit':r.returncode}
    if 'FOUND p=' in s:
        m=re.search(r'FOUND p=(\d+) q=(\d+) R=(\d+)',s)
        p,q,phi=map(int,m.groups());assert p*q==n and 1<p<n and 1<q<n and phi==(p-1)*(q-1)
        ret['status']='FOUND';ret['p']=str(p);ret['q']=str(q)
    elif 'SEARCH EMPTY' in s:ret['status']='EMPTY'
    else:ret['status']='LIMIT'
    return ret
rng=random.Random(81280)
counts={'found':0,'empty':0,'limit':0};bybits={};t0=time.perf_counter()
for b in (16,24,32,40,48,56):
    rows=[]
    for i in range(10):
        lo=1<<(b//2-1);p=int(nextprime(rng.randrange(lo,2*lo)));q=int(nextprime(rng.randrange(lo,2*lo)))
        if p==q:q=int(nextprime(q))
        n=p*q;d=abs(p-q);B=lo+128
        r=run(n,-B,2*B+1,2+i);assert r['status']=='FOUND',(p,q,r);counts['found']+=1
        r2=run(n,d+1,257,2+i)
        assert r2['status']!='LIMIT',(p,q,r2)
        if r2['status']=='FOUND':counts['found']+=1
        else:counts['empty']+=1
        rows.append({'n':str(n),'p':str(p),'q':str(q),'hit':r,'blind':r2})
    bybits[b]=rows
large=[]
for b in (128,256,512,1024,2048):
    p=int(nextprime((1<<(b//2-1))+rng.getrandbits(b//2-2)));q=int(nextprime(p+(1<<18)+rng.randrange(1<<18)))
    d=q-p;B=(1<<20);r=run(p*q,-B,2*B+1,7);assert r['status']=='FOUND',(b,r)
    counts['found']+=1;large.append({'nominal_bits':b,'gap':str(d),'result':r})
N=N280;B=1<<35;W=1<<36;targets=[]
Ls=[-B]+[j*(1<<463)//5 for j in range(1,5)]
Ls += [-(L+W-1) for L in Ls[1:]]
for L in Ls:
    r=run(N,L,W,11);print('RSA280',r,flush=True);targets.append(r)
    if r['status']=='FOUND':break
result={'counts':counts,'wall_seconds':time.perf_counter()-t0,'random_controls':bybits,'large_close_controls':large,'rsa280':targets}
(ROOT/'torus-results.json').write_text(json.dumps(result,indent=2)+'\n');print('controls',counts,'total wall',result['wall_seconds'],flush=True)
