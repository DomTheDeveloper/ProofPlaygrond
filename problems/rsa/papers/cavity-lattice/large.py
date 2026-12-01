"""GMP nextprime controls, blind windows, and rank recovery. Compile primes.c and count.c first."""
import random, math, subprocess, time, statistics, pathlib, json
root=pathlib.Path(__file__).resolve().parent
rng=random.Random(42)
def count(rows):
    s=time.perf_counter();p=subprocess.run([str(root/'count')],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True)
    return list(map(int,p.stdout.split())),time.perf_counter()-s
s=time.perf_counter();pairs=subprocess.check_output([str(root/'primes')],text=True);gen=time.perf_counter()-s
print('prime generation seconds',gen,flush=True)
results=[]
for b in [512,1024,2048]:
    P=[sorted(map(int,row.split()[1:])) for row in pairs.splitlines() if int(row.split()[0])==b]
    rows=[];meta=[];W=1<<(b//6)
    for q,p in P:
        N=p*q;lo=math.isqrt(N)+1;hi=min((1<<(b//2))-1,N//(1<<(b//2-1)));R=(lo+hi)//2
        L=rng.randrange(lo,hi+1);U=min(hi,L+W-1)
        for a,z,kind in [(L,U,'blind'),(max(lo,p-W//2),min(hi,p+W//2),'containing'),(lo,R,'broad')]:
            meta.append((kind,a<=p<=z,N,a,z,p))
            for m,k in [(1,1),(30,1),(30,2)]:rows.append((N,a,z,z,m,k))
    vals,elapsed=count(rows);assert len(vals)==len(rows)
    for kind in ['blind','containing','broad']:
        group=[(vals[3*i:3*i+3],has) for i,(j,has,*_) in enumerate(meta) if j==kind]
        assert all(c[0]>=c[1]>=c[2]>=0 and (not h or c[2]>0) for c,h in group)
        rec=dict(bits=b,window=kind,n=len(group),zero=[sum(c[k]==0 for c,h in group) for k in range(3)],one=[sum(c[k]==1 for c,h in group) for k in range(3)],median_log2_count_plus_one=[round(statistics.median(math.log2(c[k]+1) for c,h in group),3) for k in range(3)],batch_seconds_all_windows=elapsed)
        results.append(rec);print(rec,flush=True)
    i=next(i for i,(kind,has,*_) in enumerate(meta) if kind=='containing' and vals[3*i+2]==1)
    _,_,N,L,U,p=meta[i];low,high=L,U;s=time.perf_counter();queries=0
    while low<high:
        mid=(low+high)//2;c,_=count([(N,L,U,mid,30,2)]);queries+=1
        if c[0]:high=mid
        else:low=mid+1
    assert low==p and N%low==0
    rec=dict(bits=b,rank_recovery='verified with supplied containing window',prefix_queries=queries,seconds=time.perf_counter()-s);results.append(rec);print(rec,flush=True)
(root/'large-results.json').write_text(json.dumps(dict(seed=42,prime_generation_seconds=gen,results=results),indent=2)+'\n')
