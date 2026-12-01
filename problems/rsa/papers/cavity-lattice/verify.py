"""Independent brute force verification. Compile count.c first."""
import random, math, subprocess, time, pathlib
rng=random.Random(20261201)
root=pathlib.Path(__file__).resolve().parent
def brute(N,L,U,m,k):
    A=L+U; mod=m**k
    return sum((x*y-N)%mod==0 for x in range(L,U+1)
        for y in range(-(-4*N*(A-x)//(A*A)),N*(A-x)//(L*U)+1))
rows=[]; truth=[]
for _ in range(1500):
    N=rng.randrange(20,10000); L=rng.randrange(2,math.isqrt(N)+1); U=min(N-1,L+rng.randrange(0,18));m=rng.choice([1,2,3,4,5,6,7,10,12,15,30])
    if math.gcd(N,m)!=1: continue
    for k in [1,2]:
        rows.append((N,L,U,U,m,k));truth.append(brute(N,L,U,m,k))
s=time.perf_counter()
p=subprocess.run([str(root/'count')],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True)
assert list(map(int,p.stdout.split()))==truth
print('brute exact',len(rows),time.perf_counter()-s)
