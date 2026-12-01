import math,random,subprocess,time,pathlib,json
root=pathlib.Path(__file__).resolve().parent
rng=random.Random(930280)
def value(c,x):
 z=0
 for a in reversed(c):z=z*x+a
 return z
rows=[];truth=[];special=0;valid=0
for _ in range(2000):
 H=rng.randrange(1,20);D=rng.randrange(1,80);n=rng.randrange(0,70);d=rng.randrange(0,9);c=[rng.randrange(-50,51) for _ in range(d+1)]
 if rng.random()<0.25:c=[a if j<2 else a*D for j,a in enumerate(c)]
 good=all((value(c,x+2*H)-2*value(c,x+H)+value(c,x))%D==0 for x in range(D));valid+=good;special+=good and H*H%D!=0
 rows.append((n,D,H,d,*c));truth.append(f'{sum(value(c,i)//D for i in range(n))} {min(n,H)}' if good else 'INVALID')
t=time.perf_counter();out=subprocess.run([str(root/'polyfloor')],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True).stdout.splitlines();elapsed=time.perf_counter()-t;assert out==truth
print('stride predicate exact',len(rows),'valid',valid,'strictly beyond square stride',special,'seconds',elapsed)
N=1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789
L=math.isqrt(N)+1;U=min((1<<464)-1,N//(1<<463));R=math.isqrt(L*U);res=[]
assert math.gcd(N,L)==1
for d in (2,3,4,6,8,16,32,64,928):
 D=L**(d+1);Q=D//math.gcd(D,math.factorial(d));lb=math.isqrt(Q);lb+=lb*lb<Q
 rec={'degree':d,'log2_stride_lower_bound':round(math.log2(lb),3),'log2_interval_width':round(math.log2(R-L+1),3)};res.append(rec);print(rec)
(root/'stride-results.json').write_text(json.dumps(dict(checks=len(rows),valid=valid,valid_beyond_square_stride=special,seconds=elapsed,RSA280=res),indent=2)+'\n')
