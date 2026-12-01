from verify import BIN,N280,ROOT
import subprocess,json,random,time
from math import isqrt,gcd
from sympy import nextprime
rng=random.Random(98412);verified=0;limits=0
for j in range(120):
    m=2**rng.randrange(2,6);q=int(nextprime(4*m*m+rng.randrange(1000,10000)));p=int(nextprime(q+1000));n=p*q
    L=q-rng.randrange(m*m) if j%2 else rng.randrange(m*m+2,p*2)
    a=subprocess.check_output([str(BIN),str(n),'reusecheck',str(m),str(L)],text=True).splitlines()
    assert a[0].startswith('SETUP '),a
    st,f,*rest=a[1].split();f=int(f)
    ref=next((gcd(x,n) for x in range(L,L+m*m) if gcd(x,n)>1),1)
    if st=='FOUND':assert 1<f<n and n%f==0
    elif st=='EMPTY':assert ref==1
    else:limits+=1
    verified+=1
print('reuse checks',verified,'limits',limits,flush=True)
R=isqrt(N280);lo=1<<463;W=R-lo+1;m=65536
Ls=[lo+W*j//9 for j in (1,3,5,7)]
t=time.perf_counter();a=subprocess.check_output([str(BIN),str(N280),'reuse',str(m),*map(str,Ls)],text=True).splitlines();wall=time.perf_counter()-t
print('\n'.join(a),flush=True)
assert a[0].startswith('SETUP ');r={'check_count':verified,'limits':limits,'setup_cpu':float(a[0].split()[1]),'total_wall':wall,'queries':[]}
for L,line in zip(Ls,a[1:]):
    st,f,w,cpu,muls,shifts=line.split();f=int(f);assert st!='FOUND' or 1<f<N280 and N280%f==0
    r['queries'].append(dict(L=str(L),status=st,factor=str(f),width=int(w),cpu=float(cpu),modmul=int(muls),shifts=int(shifts)))
(ROOT/'reuse-results.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
