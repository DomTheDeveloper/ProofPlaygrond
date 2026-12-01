"""Exact same-shape reciprocal cancellation and checks on the public RSA-280 challenge."""
from pathlib import Path
import math,random,time,json
N=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def degree(n,C,t):
 if not t:return 0
 lo,hi=0,n.bit_length()
 while lo<hi:
  m=(lo+hi)//2
  if n*pow(t,m+1)<pow(C,m+1):hi=m
  else:lo=m+1
 assert n*pow(t,lo+1)<pow(C,lo+1)
 return lo
def poly(C,u,d):
 a=C
 for e in range(2,d+2):a=a*u+pow(C,e)
 return a+2*pow(u,d+1)
def test(n,C,x,d):
 u=C-x;D=pow(C,d+2);A=poly(C,u,d)
 assert x*A-D==(C-2*u)*pow(u,d+1)
 assert 0<=n*(x*A-D)<D
 f=n*A//D;g=(n-1)*A//D
 assert f==n//x and g==(n-1)//x and f-g==(n%x==0)
 assert f-g==int(n*A%D<A)
 return f-g
r=random.Random(267);t=time.perf_counter();checks=0;positive=0
for i in range(1600):
 C=1<<r.randrange(2,14);x=r.randrange(C//2,C+1)
 n=x*r.randrange(1,2*C) if i%3==0 else r.randrange(1,C*C)
 d=degree(n,C,C-x);positive+=test(n,C,x,d);checks+=1
for i in range(100):
 C=1<<r.randrange(3,10);l=r.randrange(C//2,C);u=min(C,l+r.randrange(1,40));n=r.randrange(1,C*C);d=degree(n,C,C-l)
 for x in range(l,u+1):positive+=test(n,C,x,d);checks+=1
print('small exact checks',checks,'divisor hits',positive,'seconds',time.perf_counter()-t,flush=True)
C=1<<464;L=math.isqrt(N)+1;U=min(C-1,N//(1<<463));R=math.isqrt(L*U);results=[]
for tag,l,u in [('low',L,R),('high',R+1,U)]:
 start=time.perf_counter();d=degree(N,C,C-l);D=pow(C,d+2);xs=[l,u,(l+u)//2]+[r.randrange(l,u+1) for _ in range(5)];found=[]
 for x in xs:
  if test(N,C,x,d):found.append(str(x))
 info={'side':tag,'degree':d+1,'denominator_exponent':464*(d+2),'source_log2_width':math.log2(u-l+1),'positions_verified':len(xs),'divisor_hits':found,'seconds':time.perf_counter()-start};print(info,flush=True);results.append(info)
Path('dyadic_results.json').write_text(json.dumps({'small_checks':checks,'positive_divisors':positive,'halves':results},indent=2)+'\n')
