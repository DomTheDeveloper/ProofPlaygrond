import random, math, subprocess, time, json, pathlib
B=pathlib.Path(__file__).parent;R=random.Random(20261201)
def run(cases):
    t=time.perf_counter();r=subprocess.run([str(B/'powerwide')],input=''.join(' '.join(map(str,c))+'\n' for c in cases),text=True,capture_output=True,check=True);return [int(s) for s in r.stdout.splitlines()],time.perf_counter()-t
cases=[];exp=[]
for _ in range(1500):
    p=R.choice([3,7,11,19,23]);k=R.randrange(1,5);D=p**k
    if D>15000:k-=1;D=p**k
    m=R.choice([v for v in [2,4,8,10,16,20,32,64,128,928] if math.gcd(v,p-1)==2 and v%p])
    a=R.randrange(-100,101)
    while a%p==0:a=R.randrange(-100,101)
    E=R.randrange(D);c=-(E+1)*pow(2,-1,D)+R.randrange(-2,3)*D
    q=R.randrange(0,4);r=(D+1)//2 if R.randrange(2) else 0;n=q*D+r
    vals=[int((a*pow(x,m,D)+c)%D+E>=D) for x in range(D)]
    cases.append((n,p,k,m,a,c,E));exp.append(q*sum(vals)+sum(vals[:r]))
got,t=run(cases);assert got==exp
print('high-degree controls',len(cases),t,flush=True)
p=3;k=1000;m=928;D=p**k;E=p**(k-1)-1;c=-2*p**(k-1);q=10**1000;n=q*D+(D+1)//2;S=p**(k-1)-p**(k-2-(k-2)//m)
z,th=run([(n,p,k,m,1,c,E)]);assert z==[q*S+S//2]
print('degree',m,'D bits',D.bit_length(),'E bits',E.bit_length(),'n digits',len(str(n)),'seconds',th,flush=True)
(B/'power-results.json').write_text(json.dumps(dict(controls=len(cases),control_seconds=t,huge=dict(p=p,k=k,degree=m,D_bits=D.bit_length(),offset_bits=E.bit_length(),prefix_digits=len(str(n)),seconds=th,expected_formula='S=3^999-3^997; answer=(10^1000)S+S/2')),indent=2)+'\n')
