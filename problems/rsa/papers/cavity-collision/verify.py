"""Independent seeded arithmetic and local comparator controls."""
import math,random,subprocess,pathlib
from sympy import nextprime
from hilo_product import hilo,check_window,plan
root=pathlib.Path(__file__).resolve().parent
def run(name,rows,direct=False):
 p=subprocess.run([str(root/name)]+(['direct'] if direct else []),input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True)
 return [s.split() for s in p.stdout.splitlines()]
def verify(N,row):
 s,v,f,t=row
 if s=='FOUND':assert 1<int(f)<N and N%int(f)==0
 elif s=='EMPTY':assert math.gcd(int(v),N)==1
 else:assert s=='LIMIT'
rng=random.Random(28020261201);rows=[]
for i in range(600):
 p=int(nextprime(rng.randrange(1<<20,1<<21)));q=int(nextprime(rng.randrange(1<<21,1<<22)));n=p*q;B=1<<rng.randrange(0,8);s=rng.randrange(1,32);L=rng.randrange(2,p*2) if i%2 else max(2,p-rng.randrange(B*B)*s)
 rows.append((n,L,B,s))
for x,y,r in zip(run('interval',rows),run('interval',rows,True),rows,strict=True):
 verify(r[0],x)
 if x[0]=='EMPTY':assert y[0]=='EMPTY' and x[1]==y[1]
rng=random.Random(280928);groups=[]
for _ in range(150):
 p=int(nextprime(rng.randrange(1<<16,1<<17)));q=int(nextprime(rng.randrange(1<<17,1<<18)));n=p*q;B=1<<rng.randrange(0,7)
 rr=[(rng.randrange(1,n),rng.randrange(1,80)),(B*rng.randrange(1,4),1),(p,1),(p*rng.randrange(1,10),rng.randrange(1,10)),(max(1,p-B*B//2),1),(n-B+1,1),(n+1,1),(n+rng.randrange(1,100),rng.randrange(1,16))]
 groups.append((n,B,rr))
data=''.join(f'{n} {B} {len(rr)}\n'+''.join(f'{L} {S}\n' for L,S in rr) for n,B,rr in groups)
lines=iter(subprocess.run([str(root/'reuse')],input=data,text=True,capture_output=True,check=True).stdout.splitlines())
for n,B,rr in groups:
 assert next(lines).startswith('PREP ')
 for L,S in rr:
  v=next(lines).split();verify(n,v);z=1
  for j in range(B*B):z=z*(L+S*j)%n
  if v[0]=='EMPTY':assert int(v[1])==z
assert next(lines,None) is None
rng=random.Random(931280);rows=[];known=[]
for i in range(800):
 p=int(nextprime(rng.randrange(1<<20,1<<21)));q=int(nextprime(rng.randrange(1<<21,1<<22)));a=rng.randrange(1,20);b=rng.randrange(1,20);B=1<<rng.randrange(0,8);K0=a*p+b*q;K=max(0,K0-rng.randrange(B*B)) if i%2 else rng.randrange(0,K0*2);g=rng.choice([2,3,5,7,11,p,q,1]) if i%10==0 else rng.randrange(2,1000)
 rows.append((p*q,g,a,b,K,B));known.append(K<=K0<K+B*B)
for x,y,h,r in zip(run('geometric',rows),run('geometric',rows,True),known,rows,strict=True):
 verify(r[0],x)
 if x[0]=='EMPTY':assert y[0]=='EMPTY' and x[1]==y[1] and not h
rng=random.Random(271828)
for _ in range(3000):
 L=rng.randrange(2,10000);U=L+rng.randrange(0,20000);B=1<<rng.randrange(0,8);K=rng.randrange(0,2000);T=rng.randrange(0,70);g,p,u=plan(L,U,B,K,T);a=sorted(x+2*i for b,starts in g.items() for x in starts for i in range(b*b));orig=list(range(L|1,U+1,2));assert a==orig[:len(a)] and len(a)+p==len(orig);assert u==sum(b*(len(x)+1) for b,x in g.items())<=K and sum(map(len,g.values()))<=T
for _ in range(240):
 p=int(nextprime(rng.randrange(1<<12,1<<13)));q=int(nextprime(rng.randrange(1<<12,1<<13)));p,q=max(p,q),min(p,q)
 if p==q:continue
 N=p*q;L=math.isqrt(N)+1;U=min((1<<13)-1,N//(1<<12));R=rng.randrange(L,U+1);cap=rng.choice([0,10,50,100,1000,10000]);r=hilo(N,R,domain=(L,U),max_B=128,max_units=cap,max_blocks=128);d=r['direction'];assert d=='UNKNOWN' or (d=='FOUND' and R==p) or (d=='HIGHER' and R<p) or (d=='LOWER' and R>p);assert sum(v['units'] for v in r.get('attempts',[]))<=cap
 a=rng.randrange(L,U+1);b=rng.randrange(a,U+1);r=check_window(N,a,b,max_B=128,max_units=cap,max_blocks=128)
 if r['status']=='EMPTY':assert not a<=p<=b
 if r['status']=='FACTORED':assert r['factors']==[q,p]
print('All independent controls passed.')
