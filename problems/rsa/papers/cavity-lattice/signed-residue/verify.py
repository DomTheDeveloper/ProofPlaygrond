import math, random, subprocess, time, json
from fractions import Fraction
from pathlib import Path
RNG=random.Random(270271)
DIR=Path(__file__).resolve().parent
N=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def poly(c,x):
 z=0
 for v in reversed(c):z=z*x+v
 return z
def deform(p,m,a,c,R,x):return c+a*x**m*(1+p*poly(R,x))
def ap(A,B,r,D):return (B-r)//D-(A-1-r)//D if A<=B else 0
def rank(p,k,m,h,r,a,c,A,B,R):
 t=time.perf_counter(); z,w=map(int,subprocess.check_output([str(DIR/'signed_rank'),*map(str,[p,k,m,h,r,a,c,A,B,len(R)-1,*R])],text=True).split());return z,w,time.perf_counter()-t
def floor_sum(n,m,a,b):
 s=0
 while n:
  qa,a=divmod(a,m);qb,b=divmod(b,m);s+=qa*n*(n-1)//2+qb*n
  z=a*n+b
  if z<m:return s
  n,b=divmod(z,m);m,a=a,m
 return s
def arank(n,m,a,b,l,h):return floor_sum(n,m,-a,h-b)-floor_sum(n,m,-a,l-1-b) if n>0 and l<=h else 0
def degree(n,C,b):
 m=1
 while n*b**m>=C**m:m+=2
 return m
def Bpoly(C,m,u):
 # A/2 = u^m + (C/2)*sum_{j=0}^{m-1} C^(m-1-j)*u^j
 if u==C:raise ValueError()
 return u**m+(C//2)*(C**m-u**m)//(C-u)
def odd_cross(n,C,m,x,t):
 assert x%2 and n%2 and n>=(1<<t)
 u=C-x;D=C**(m+1);B=Bpoly(C,m,u);A=2*B;M=1<<t
 y0=n*pow(x,-1,M)%M
 assert x*A-D==(C-2*u)*u**m
 assert 0<=n*(x*A-D)<D
 v=(n*A-y0*D)//(M*D)-((n-M)*A-y0*D)//(M*D)
 true=(n-y0*x)//(M*x)-(n-M-y0*x)//(M*x)
 assert v==true==int(n%x==0)
 return v
def reindex_params(n,C,m,t):
 H=C//2;M=H*H; c=(n-(1<<t))*pow(n,-1,M)%M
 lam=pow(c,pow(m,-1,1<<max(1,M.bit_length()-3)),M);assert pow(lam,m,M)==c
 eta=H*pow(m,-1,M)%M;beta=((lam-1)*eta)%M
 return M,lam,beta
def overlap(n,C,m,t,a,b):
 M,lam,beta=reindex_params(n,C,m,t);i0=a//2;i1=(b-1)//2
 z=arank(i1-i0+1,M//2,lam,lam*i0+(lam+beta-1)//2,i0,i1)
 return z,(M,lam,beta,i0,i1)
def find_matches(z,params):
 M,lam,beta,l,h=params;out=[];b=(lam+beta-1)//2;md=M//2
 def rec(lo,hi,cnt):
  if not cnt:return
  if lo==hi:
   j=(lam*lo+b)%md;assert l<=j<=h and cnt==1;out.append((2*lo+1,2*j+1));return
  mid=(lo+hi)//2;left=arank(mid-lo+1,md,lam,lam*lo+b,l,h)
  rec(lo,mid,left);rec(mid+1,hi,cnt-left)
 rec(l,h,z);return out
def saw(a,b):
 # scaled sawtooth with integer numerator and denominator 2*b
 return 0 if a%b==0 else 2*(a%b)-b
def dedekind(a,b):
 return Fraction(sum(saw(x,b)*saw(a*x,b) for x in range(b)),4*b*b)
def dedekind_fast(a,b):
 # remove common gcd and use classical coprime reciprocity
 g=math.gcd(a,b);a//=g;b//=g;a%=b;res=Fraction(0);sign=1
 while a:
  res+=sign*(Fraction(a*a+b*b+1,12*a*b)-Fraction(1,4));a,b=b%a,a;sign=-sign
 return res

def main():
 results={};start=time.perf_counter()
 # full periods and nonzero/singular source cylinders; arbitrary signed target bands
 for i in range(1600):
  p=RNG.choice([2,3,5,7]);k=RNG.randrange(1,5);D=p**k;m=RNG.randrange(1,18)
  while m%p==0:m+=1
  a=RNG.randrange(-15,16)
  while a%p==0:a+=1
  c=RNG.randrange(-30,31);R=[RNG.randrange(-8,9) for _ in range(RNG.randrange(1,5))];h=RNG.randrange(k+1);r=RNG.randrange(p**h)
  A=RNG.randrange(-2*D,2*D+1);B=A+RNG.randrange(-1,4*D+1)
  z,w,dt=rank(p,k,m,h,r,a,c,A,B,R)
  want=sum(ap(A,B,deform(p,m,a,c,R,x)%D,D) for x in range(r,D,p**h))
  assert z==want,(p,k,m,h,r,a,c,A,B,R,z,want)
 # variable offsets E(x) depending on x modulo p^h, with arbitrary huge target shifts
 for i in range(250):
  p=RNG.choice([2,3,5]);k=RNG.randrange(1,5);D=p**k;m=RNG.randrange(1,13)
  while m%p==0:m+=1
  a=1;c=RNG.randrange(-20,21);R=[2,-3,1];h=RNG.randrange(min(k,2)+1);H=p**h
  E=[RNG.randrange(0,3*D+1) for _ in range(H)]
  got=sum(rank(p,k,m,h,r,a,c,-E[r],-1,R)[0] for r in range(H))
  want=sum((deform(p,m,a,c,R,x)+E[x%H])//D-deform(p,m,a,c,R,x)//D for x in range(D));assert got==want
 results['deformed_rank_checks']=1600;results['variable_offset_checks']=250;results['rank_test_wall_s']=time.perf_counter()-start
 # huge non-reflected arbitrary target band; verify a different exact formula in Python for p=3 (m even -> sole nonzero power residue 1)
 p=3;k=1000;m=928;D=p**k;a=5;c=-123;R=[7,11,-3,0,2];A=-D//13;B=D//7+12345
 z,w,dt=rank(p,k,m,0,0,a,c,A,B,R)
 want=3**(k-(k+m-1)//m)*ap(A,B,c,D)+sum(2*3**((m-1)*t)*ap(A,B,c+a*3**(m*t),3**(m*t+1)) for t in range((k-1)//m+1));assert z==want
 results['large_mixed_degree']={'degree':m+len(R)-1,'modulus_bits':D.bit_length(),'target_width_bits':(B-A+1).bit_length(),'classes':w,'wall_s':dt,'count':str(z),'independent_formula_ok':True}
 # Exact dyadic odd product crossings, multiple shift sizes and exhaustive comparisons of affine overlap
 pos=0;start=time.perf_counter()
 for i in range(2200):
  C=1<<RNG.randrange(2,12);x=RNG.randrange(C//2,C)|1;n=(x*(RNG.randrange(1,2*C)|1)) if i%3==0 else RNG.randrange(1,C*C)|1
  t=RNG.randrange(1,max(2,min(n.bit_length(),10)));n=max(n,(1<<t)+1);m=degree(n,C,C-x);pos+=odd_cross(n,C,m,x,t)
 for i in range(1200):
  C=1<<RNG.randrange(2,8);a=RNG.randrange(0,C//2+1);b=RNG.randrange(a,C//2+1);n=RNG.randrange(5,C*C)|1;t=RNG.randrange(1,n.bit_length());m=degree(n,C,b)
  z,params=overlap(n,C,m,t,a,b);M,lam,beta,*_=params
  us=list(range(a|1,b+1,2));want=sum(1 for u in us if (lam*u+beta)%M in us);assert z==want
  # compare complete congruences at the actual polynomial denominator
  D=C**(m+1)*(1<<(t-1));vset={n*Bpoly(C,m,u)%D for u in us};actual=sum(((n-(1<<t))*Bpoly(C,m,u))%D in vset for u in us)
  assert actual<=z
 results.update(odd_product_checks=2200,odd_product_hits=pos,affine_overlap_checks=1200,odd_tests_wall_s=time.perf_counter()-start)
 # Public localized Dedekind and collision identities, direct rational and gcd comparisons
 start=time.perf_counter();pr=[p for p in range(3,100) if all(p%d for d in range(2,math.isqrt(p)+1))];dc=0;lc=0
 for i in range(350):
  n=RNG.randrange(3,250)|1;a=RNG.randrange(1,220);g=math.gcd(a,n);d=dedekind(a,n)+dedekind(n,a);assert d==dedekind_fast(a,n)+dedekind_fast(n,a);assert 12*a*n*d+3*a*n-a*a-n*n==g*g;dc+=1
 for i in range(300):
  p,q=sorted(RNG.sample(pr,2));n=p*q;b=math.isqrt(n);l=RNG.randrange(1,b+1);u=RNG.randrange(l,b+1)
  G=sum(math.gcd(a,n)-1 for a in range(l,u+1));W=sum(math.gcd(a,n)**2-1 for a in range(l,u+1));count=u//p-(l-1)//p
  assert G==(p-1)*count and W==(p*p-1)*count
  # full collision moment via histogram (independent, not quadratic pairs)
  hist=[0]*n
  for x in range(n):hist[x*x%n]+=1
  assert sum(v*v for v in hist)==4*n-2*(p+q)+1
  if count:assert W//G-1==p
  lc+=1
 results.update(dedekind_checks=dc,localized_collision_checks=lc,public_count_tests_wall_s=time.perf_counter()-start)
 # actual public challenge: power-of-two shift sweep, low-mod rank + exact higher-mod comparison on any survivors
 C=1<<464;L=math.isqrt(N)+1;U=min(C-1,N//(C//2));R=math.isqrt(L*U);target=[]
 for side,l,h in [('lower',L,R),('upper',R+1,U)]:
  a,b=C-h,C-l;m=degree(N,C,b);start=time.perf_counter();cap=(b-a).bit_length();counts=[];survivors=[];exact=0
  for t in range(1,cap):
   z,params=overlap(N,C,m,t,a,b)
   if z:
    counts.append((t,z))
    if z>100:raise RuntimeError(('unexpected large overlap',t,z))
    for u,v in find_matches(z,params):
     mod=C**(m+1)*(1<<(t-1));match=(N*Bpoly(C,m,v)-(N-(1<<t))*Bpoly(C,m,u))%mod==0;exact+=match
     survivors.append({'step_exp':t,'u':str(u),'v':str(v),'full_match':match})
  # t >= cap fixes inputs mod 2^t, hence u=v if in interval; cannot match odd B mod full denominator.
  target.append(dict(side=side,degree=m,denominator_exponent=464*(m+1),width_log2=math.log2(b-a+1),odd_positions_log2=math.log2((b-1)//2-a//2+1),low_modulus_exponent=2*(464-1),explicit_steps=cap-1,analytic_steps=N.bit_length()-cap,low_mod_matches=counts,exact_matches=exact,low_survivors=survivors,wall_s=time.perf_counter()-start))
 results['RSA280']=target
 (DIR/'results.json').write_text(json.dumps(results,indent=2)+'\n'); print(json.dumps(results,indent=2),flush=True)
if __name__=='__main__':main()
