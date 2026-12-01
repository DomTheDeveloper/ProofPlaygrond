import subprocess,random,time,json,math
from pathlib import Path
N=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def run(n,k,L,U,A,B,cap=100000):
 t=time.perf_counter();s=subprocess.check_output(['./hyperbola',str(k),str(cap),*map(str,[n,L,U,A,B])],text=True).split();f=int(s[2]);assert not f or 1<f<n and n%f==0;return (None if s[0]=='LIMIT' else int(s[0]),int(s[1]),f,time.perf_counter()-t)
r=random.Random(280267);t=time.perf_counter();checks=0
for i in range(1800):
 k=r.randrange(1,10);D=1<<k;n=2*r.randrange(1,10000)+1;L=r.randrange(-2*D,2*D+1);U=L+r.randrange(-1,3*D+1);A=r.randrange(-2*D,2*D+1);B=A+r.randrange(-1,3*D+1)
 want=0
 if A<=B:
  for x in range(L,U+1):
   if x%2:
    y=n*pow(x,-1,D)%D;want+=(B-y)//D-(A-1-y)//D
 got,nd,f,dt=run(n,k,L,U,A,B);assert got==want,(i,n,k,L,U,A,B,got,want);checks+=1
for i in range(400):
 p=2*r.randrange(3,200)+1;q=2*r.randrange(3,200)+1;n=p*q;L=r.randrange(2,400);U=L+r.randrange(0,100);A=max(1,(n+U-1)//U);B=n//L
 if A>B:continue
 defect=max(abs(L*A-n),abs(U*B-n));k=max(1,defect.bit_length());want=sum(n%x==0 and A<=n//x<=B for x in range(L,U+1));got,nd,f,dt=run(n,k,L,U,A,B);assert got==want,(i,n,k,L,U,A,B,got,want);checks+=1
print('checks',checks,'seconds',time.perf_counter()-t,flush=True)
L=math.isqrt(N)+1;U=min((1<<464)-1,N//(1<<463));R=math.isqrt(L*U);results=[]
for tag,l,u in [('low',L,R),('high',R+1,U)]:
 a=(N+u-1)//u;b=N//l;defect=max(abs(l*a-N),abs(u*b-N));K=defect.bit_length();print(tag,'exact modulus exponent',K,flush=True)
 for k in (16,24,28,K):
  got,nd,f,dt=run(N,k,l,u,a,b,cap=100000);res={'side':tag,'k':k,'exact':k==K,'count':None if got is None else str(got),'nodes':nd,'wall_s':dt,'factor':str(f) if f else None};results.append(res);print({**res,'count':None if got is None else math.log2(got)},flush=True)
Path('hyperbola_results.json').write_text(json.dumps({'checks':checks,'target':results},indent=2)+'\n')
