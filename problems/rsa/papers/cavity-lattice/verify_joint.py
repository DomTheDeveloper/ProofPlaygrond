import random, subprocess, time, json, math
from pathlib import Path
r=random.Random(265266); start=time.perf_counter()
def run(p,k,c,L,U,A,B,cap=100000):
 t=time.perf_counter();s=subprocess.check_output(['./joint',str(p),str(k),str(len(c)-1),str(cap),*map(str,c),*map(str,[L,U,A,B])],text=True).split();return (None if s[0]=='LIMIT' else int(s[0]),int(s[1]),time.perf_counter()-t)
def poly(c,x):
 z=0
 for a in reversed(c):z=z*x+a
 return z
def direct(p,k,c,L,U,A,B):
 D=p**k;return sum((B-poly(c,x))//D-(A-1-poly(c,x))//D for x in range(L,U+1)) if A<=B else 0
for i in range(2600):
 p=r.choice([2,3,5,7]);k=r.randrange(0,6);d=r.randrange(0,8);c=[r.randrange(-100,101) for _ in range(d+1)];D=p**k
 L=r.randrange(-2*D,2*D+1);U=L+r.randrange(-1,min(3*D,500)+1);A=r.randrange(-2*D,2*D+1);B=A+r.randrange(-1,3*D+1)
 got,nodes,dt=run(p,k,c,L,U,A,B);want=direct(p,k,c,L,U,A,B)
 assert got==want,(i,p,k,c,L,U,A,B,got,want)
for i in range(600):
 p=r.choice([2,3,5,7]);k=r.randrange(2,6);D=p**k;c=[r.randrange(-100,101),0,r.randrange(-100,101),0,r.randrange(-100,101)];H=D//p if all(j*c[j]%p==0 for j in range(1,len(c))) else D
 L=0;U=(H-1)//2;A=r.randrange(-D,D+1);B=A+r.randrange(0,2*D)
 got,nodes,dt=run(p,k,c,L,U,A,B);want=direct(p,k,c,L,U,A,B);assert got==want,(i,p,k,c,L,U,A,B,got,want)
for i in range(600):
 p=r.choice([2,3,5]);k=r.randrange(0,7);D=p**k;c=[r.randrange(-100,101) for _ in range(r.randrange(1,7))];L=r.randrange(-D,D+1);U=L+r.randrange(0,400);h=r.randrange(0,10*D+1)
 got,nodes,dt=run(p,k,c,L,U,-h,-1);want=sum((poly(c,x)+h)//D-poly(c,x)//D for x in range(L,U+1));assert got==want,(p,k,c,L,U,h,got,want)
print('3800 checks passed',time.perf_counter()-start,flush=True)
def ap(A,B,r,m):return (B-r)//m-(A-1-r)//m
def square_count(k,A,B):
 D=1<<k;ans=ap(A,B,0,D)*(1<<(k//2))
 for j in range((k-1)//2+1):
  e=k-2*j;v=1<<(2*j);m=1<<min(e,3);mult=(1<<j)*(1 if e==1 else 2 if e==2 else 4)
  ans+=ap(A,B,v,v*m)*mult
 return ans
k=928;D=1<<k; A=D//7;B=D//3
results=[]
for tag,L,U in [('full',0,D-1),('quarter',0,D//4-1),('full periods + tail',-100,3*D+149)]:
 got,nodes,dt=run(2,k,[0,0,1],L,U,A,B)
 full=square_count(k,A,B)
 if tag=='full':want=full
 elif tag=='quarter':want=(full//2+int(A<=0<=B)-int(A<=((D//4)**2)%D<=B))//2
 else:want=3*full+direct(2,k,[0,0,1],-100,149,A,B)
 assert got==want,(tag,got,want)
 results.append(dict(tag=tag,source_positions=str(U-L+1),target_levels=str(B-A+1),count=str(got),nodes=nodes,wall_s=dt));print(tag,'nodes',nodes,'s',dt,'log2 count',math.log2(got),flush=True)
L=D//13;U=L+D//7;got,nodes,dt=run(2,k,[0,0,1],L,U,A,B,10000)
results.append(dict(tag='arbitrary incomplete',count=None if got is None else str(got),nodes=nodes,wall_s=dt));print('arbitrary incomplete',got,nodes,dt,flush=True)
Path('joint_results.json').write_text(json.dumps({'checks':3800,'benchmarks':results},indent=2)+'\n')
