"""Exact boundary cancellation under polynomial translations/reflections."""
from math import comb
import random,time,json
from pathlib import Path
def poly(c,x):
 z=0
 for a in reversed(c):z=z*x+a
 return z
def transform(c,a,b):
 return [sum(c[i]*comb(i,j)*a**j*b**(i-j) for i in range(j,len(c))) for j in range(len(c))]
def newton_sum(c,l,u):
 if l>u:return 0
 v=[poly(c,l+i) for i in range(len(c))];ans=0;n=u-l+1
 while v:
  j=len(c)-len(v);ans+=v[0]*comb(n,j+1);v=[v[i+1]-v[i] for i in range(len(v)-1)]
 return ans
def direct(c,D,l,u):return sum(poly(c,x)//D for x in range(l,u+1))
def cancel_shift(P,Q,D,L,U,t):
 T=transform(P,1,t);d=max(len(T),len(Q));T+= [0]*(d-len(T));Q=Q+[0]*(d-len(Q));R=[]
 for q,p in zip(Q,T):
  z,r=divmod(q-p,D)
  if r:raise ValueError('not an exact translated congruence')
  R.append(z)
 if t>=0:edge=direct(P,D,U+1,U+t)-direct(P,D,L,L+t-1)
 else:edge=direct(P,D,L+t,L-1)-direct(P,D,U+t+1,U)
 return newton_sum(R,L,U)+edge
def cancel_reflect(P,Q,D,L,U):
 T=transform(P,-1,L+U);d=max(len(T),len(Q));T+=[0]*(d-len(T));Q=Q+[0]*(d-len(Q));R=[]
 for q,p in zip(Q,T):
  z,r=divmod(q-p,D)
  if r:raise ValueError('not an exact reflected congruence')
  R.append(z)
 return newton_sum(R,L,U)
r=random.Random(267268);start=time.perf_counter()
for i in range(1600):
 D=r.randrange(1,10000);P=[r.randrange(-100,101) for _ in range(r.randrange(1,8))];R=[r.randrange(-30,31) for _ in P];L=r.randrange(-100,101);U=L+r.randrange(0,120);t=r.randrange(-30,31)
 T=transform(P,1,t) if i%2==0 else transform(P,-1,L+U);Q=[a+D*b for a,b in zip(T,R)]
 got=cancel_shift(P,Q,D,L,U,t) if i%2==0 else cancel_reflect(P,Q,D,L,U)
 assert got==direct(Q,D,L,U)-direct(P,D,L,U),(i,got)
print('1600 exact telescoping tests',time.perf_counter()-start,flush=True)
D=1<<928;L=-(1<<510)+17;U=(1<<927)+123;P=[5,-9,17,-3,2];R=[19,0,0,1,0];t=3;T=transform(P,1,t);Q=[a+D*b for a,b in zip(T,R)]
a=time.perf_counter();z=cancel_shift(P,Q,D,L,U,t);dt=time.perf_counter()-a
F=lambda n:(n*(n+1)//2)**2
want=19*(U-L+1)+F(U)-F(L-1)+direct(P,D,U+1,U+t)-direct(P,D,L,L+t-1)
assert z==want
print('huge shift check',U-L+1,'positions',dt,'seconds',flush=True)
Path('telescope_results.json').write_text(json.dumps({'checks':1600,'source_positions':str(U-L+1),'degree':4,'modulus_exponent':928,'shift':3,'boundary_positions':6,'wall_s':dt,'result':str(z)},indent=2)+'\n')
