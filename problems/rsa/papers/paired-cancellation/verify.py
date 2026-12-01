import random, subprocess, time, json, math, pathlib
import sys; sys.set_int_max_str_digits(0)
R=random.Random(20261201); BASE=pathlib.Path(__file__).parent
BIN=str(BASE/'paired')
def run(cases,mode=0):
    data=''.join(' '.join(map(str,(*c,mode)))+'\n' for c in cases)
    t=time.perf_counter();r=subprocess.run([BIN],input=data,text=True,capture_output=True,check=True);elapsed=time.perf_counter()-t
    return [int(x) for x in r.stdout.splitlines()],elapsed
def direct(c):
    n,p,k,a,b,c0,e0,step,emax=c;D=p**k
    return sum((a*x*x+b*x+c0+min(emax,e0+x//step))//D-(a*x*x+b*x+c0)//D for x in range(n))
cases=[]
for _ in range(4000):
    p=R.choice([3,5,7,11,13,17,29,97,101,1009]);k=R.randrange(1,12);D=p**k
    n=R.randrange(0,500);a=R.randrange(-100,101)
    while a%p==0:a=R.randrange(-100,101)
    b=R.randrange(-1000,1001);c=R.randrange(-10000,10001);emax=R.randrange(min(D,101));e0=R.randrange(emax+1);step=R.randrange(1,1000)
    cases.append((n,p,k,a,b,c,e0,step,emax))
# Forced singular discriminants, arbitrary signed polynomial coefficients.
for _ in range(1000):
    p=R.choice([3,5,7,11,13]);k=R.randrange(1,15);D=p**k;n=R.randrange(0,700);a=R.randrange(1,100)
    while a%p==0:a+=1
    b=R.randrange(-1000,1001);v=R.randrange(k+1);delta=p**v*R.choice([0,1,4,9,11,13]);j=R.randrange(1,min(D,30))
    c=((b*b-delta)*pow(4*a,-1,D))%D-j
    cases.append((n,p,k,a,b,c,j,1,j))
expected=[direct(c) for c in cases];got,t=run(cases);assert got==expected
print('random / singular:',len(cases),'time',t,flush=True)
# Huge prefix, independent full-period check for small denominators.
period=[];exp=[]
for _ in range(120):
    p=R.choice([3,5,7,11,13]);k=R.randrange(1,5);D=p**k;n=10**R.randrange(40,180)+R.randrange(10000)
    a=R.randrange(1,100)
    while a%p==0:a+=1
    b=R.randrange(-100,100);c=R.randrange(-100,100);e=R.randrange(min(D,50));
    case=(n,p,k,a,b,c,e,1,e);period.append(case)
    q,r=divmod(n,D);exp.append(q*direct((D,*case[1:]))+direct((r,*case[1:])))
got,tp=run(period);assert got==exp
# Huge denominator, forced singular and nonsingular roots; independent hand formulas.
large=[];exp=[]
for p in [3,5,7,13,101,1000000007]:
    for k in [25,100,500]:
        D=p**k;n=10**(len(str(D))+30)+17
        for delta in [0,1,p**2,p**3]:
            case=(n,p,k,1,0,-delta-1,1,1,1);large.append(case)
            if delta==0:mod=p**((k+1)//2);roots=[0]
            elif delta==1:mod=D;roots=[1,D-1]
            elif delta==p*p:mod=p**(k-1);roots=[p,mod-p]
            else:mod=1;roots=[]
            exp.append(sum((n-1-r)//mod+1 for r in roots))
got,tl=run(large);assert got==exp
print('huge prefix checks',len(period),'huge denominator checks',len(large),'times',tp,tl,flush=True)
# Benchmark: same GMP program, compressed vs direct. Include process startup.
bench=(10000000,3,15,7,-200,31,16,100000,128)
x,tc=run([bench]);y,td=run([bench],1);assert x==y
print('benchmark',x,tc,td,td/tc,flush=True)
# Very large prefix / modulus with genuine nonzero result (singular root included).
huge=(10**1000,3,500,1,0,-1,1,1,32)
z,th=run([huge]);print('huge',len(str(z[0])),th,flush=True)
results=dict(random_singular_cases=len(cases),period_cases=len(period),huge_denominator_cases=len(large),random_seconds=t,period_seconds=tp,huge_denominator_seconds=tl,benchmark=dict(input=list(map(str,bench)),result=str(x[0]),compressed_seconds=tc,direct_seconds=td,speedup=td/tc),huge=dict(input=list(map(str,huge)),result=str(z[0]),seconds=th))
(BASE/'results.json').write_text(json.dumps(results,indent=2)+'\n')
