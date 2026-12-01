import random, subprocess, time, pathlib, json, sys
sys.set_int_max_str_digits(0)
B=pathlib.Path(__file__).parent;R=random.Random(20261201)
def run(name,cases):
    t=time.perf_counter();r=subprocess.run([str(B/name)],input=''.join(' '.join(map(str,c))+'\n' for c in cases),text=True,capture_output=True,check=True);return [int(s) for s in r.stdout.splitlines()],time.perf_counter()-t
def direct(n,p,k,a,b,c,E):
    D=p**k;return sum((a*x*x+b*x+c+E)//D-(a*x*x+b*x+c)//D for x in range(n))
cases=[];expected=[]
for i in range(1500):
    p=R.choice([3,7,11,19]);k=R.randrange(1,6);D=p**k
    if D>25000: k-=1;D=p**k
    E=R.randrange(D);a=R.randrange(-30,31)
    while a%p==0:a=R.randrange(-30,31)
    b=0 if i>=1000 else R.randrange(-50,51)
    j0=(E+1)*pow(2,-1,D)%D;c=(b*b*pow(4*a,-1,D)-j0)%D-D*R.randrange(0,4)
    q=R.randrange(0,4);r=(D+1)//2 if i>=1000 else 0;n=q*D+r
    cases.append((n,p,k,a,b,c,E));expected.append(q*direct(D,p,k,a,b,c,E)+direct(r,p,k,a,b,c,E))
got,t=run('wide',cases);assert got==expected
print('wide symmetry controls:',len(cases),t,flush=True)
# Independent geometric-series answer for the 1/3 band and 500-digit power exponent.
p=3;k=500;D=p**k;E=p**(k-1)-1;c=-2*p**(k-1);q=10**1000;n=q*D+(D+1)//2
S=p**(k-1)-p**((k-2)//2);expected=q*S+S//2
z,th=run('wide',[(n,p,k,1,0,c,E)]);assert z==[expected]
print('huge band E bits:',E.bit_length(),'n digits:',len(str(n)),'seconds',th,flush=True)
# Same full-period input and same hardware for three modes.
p=3;k=13;D=p**k;E=p**(k-1)-1;c=-2*p**(k-1);n=D
w,tw=run('wide',[(n,p,k,1,0,c,E)]);a,ta=run('paired',[(n,p,k,1,0,c,E,1,E,0)]);d,td=run('paired',[(n,p,k,1,0,c,E,1,E,1)]);assert w==a==d
print('benchmark',w,'wide',tw,'offset-enumeration',ta,'direct',td,flush=True)
(B/'wide-results.json').write_text(json.dumps(dict(controls=len(cases),control_seconds=t,huge=dict(p=3,k=500,offset_bits=(3**499-1).bit_length(),n_digits=len(str(10**1000*3**500+(3**500+1)//2)),seconds=th,expected_formula='S=3^499-3^249; answer=(10^1000)S+S/2'),benchmark=dict(n=n,D=D,E=E,result=w[0],wide_seconds=tw,offset_seconds=ta,direct_seconds=td,offset_speedup=ta/tw,direct_speedup=td/tw)),indent=2)+'\n')
