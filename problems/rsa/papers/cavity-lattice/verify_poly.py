import random, subprocess, time, math, json, pathlib
root=pathlib.Path(__file__).resolve().parent
rng=random.Random(2802026)
def calc(rows):
 t=time.perf_counter();out=subprocess.run([str(root/'polyfloor')],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True);return [tuple(map(int,s.split())) for s in out.stdout.splitlines()],time.perf_counter()-t
def horner(c,x):
 y=0
 for a in reversed(c):y=y*x+a
 return y
def row(n,D,H,c):return (n,D,H,len(c)-1,*c)
rows=[];truth=[]
for _ in range(2500):
 H=rng.randrange(1,70);D=rng.choice([k for k in range(1,H*H+1) if H*H%k==0]);n=rng.randrange(0,180);c=[rng.randrange(-1000,1001) for _ in range(rng.randrange(1,10))];rows.append(row(n,D,H,c));truth.append(sum(horner(c,i)//D for i in range(n)))
ans,t=calc(rows);assert [x[0] for x in ans]==truth and all(v==min(r[0],r[2]) for r,(_,v) in zip(rows,ans));print('random exact',len(rows),t,flush=True)
rows=[];truth=[]
for _ in range(100):
 H=rng.randrange(2,35);D=H*H;n=rng.randrange(10**60,10**61);c=[rng.randrange(-100,101) for _ in range(rng.randrange(1,8))];rows.append(row(n,D,H,c));vals=[horner(c,i) for i in range(len(c))];s=0
 for j in range(len(c)):s+=math.comb(n,j+1)*vals[0];vals=[b-a for a,b in zip(vals,vals[1:])]
 q,r=divmod(n,D);R=q*sum(horner(c,i)%D for i in range(D))+sum(horner(c,i)%D for i in range(r));truth.append((s-R)//D)
ans,t2=calc(rows);assert [x[0] for x in ans]==truth;print('huge-prefix exact',len(rows),t2,flush=True)
bench=[]
for n,H in [(1000000,100),(1000000,1000),(10000000,1000),(10**100,1000)]:
 D=H*H;c=[19,-21,3,4,-9,16,1];ans,t3=calc([row(n,D,H,c)]);rec=dict(n=str(n),D=D,H=H,degree=len(c)-1,branches=ans[0][1],implicit_seconds=t3)
 if n<=10000000:
  a=time.perf_counter();out=subprocess.run([str(root/'polyfloor_direct')],input=' '.join(map(str,row(n,D,H,c)))+'\n',capture_output=True,text=True,check=True);rec['direct_seconds']=time.perf_counter()-a;assert int(out.stdout.strip())==ans[0][0];rec['speedup']=rec['direct_seconds']/t3
 bench.append(rec);print(rec,flush=True)
(root/'poly-results.json').write_text(json.dumps(dict(random_checks=2500,random_seconds=t,huge_checks=100,huge_seconds=t2,benchmarks=bench),indent=2)+'\n')
