import math,random,time,subprocess,json,pathlib,resource
from sympy import nextprime
root=pathlib.Path(__file__).resolve().parent
rng=random.Random(202612012207)
N=int('1790707753365795418841729699379193276395981524363782327873718589639655966058578374254964039644910359346857311359948708984278578450069871685344678652553655035251602806563637363071753327728754995053415389279785107516999221971781597724733184279534477239566789173532366357270583106789')
def run(rows):
 t=time.perf_counter(); p=subprocess.run([str(root/'stridegeo')],input=''.join(' '.join(map(str,r))+'\n' for r in rows),text=True,capture_output=True,check=True);wall=time.perf_counter()-t
 out=[]
 for r,line in zip(rows,p.stdout.splitlines(),strict=True):
  s,v,f,c=line.split();v,f=int(v),int(f)
  assert s in ('EMPTY','FOUND','LIMIT')
  if s=='FOUND':assert 1<f<r[0] and r[0]%f==0 and f*(r[0]//f)==r[0]
  if s=='EMPTY':assert math.gcd(v,r[0])==1
  out.append(dict(status=s,product=str(v),factor=str(f),cpu=float(c)))
 return out,wall

def residues(n,a,b,m):
 assert math.gcd(n,m)==1
 return sorted({(a*u+b*(n%m)*pow(u,-1,m))%m for u in range(m) if math.gcd(u,m)==1})
def ceilblock(count):return 1<<(((max(1,count)-1).bit_length()+1)//2)
def plan(n,a,b,L,U,m):
 rr=residues(n,a,b,m); rows=[]
 for r in rr:
  K=L+(r-L)%m
  if K<=U:
   cnt=(U-K)//m+1;B=ceilblock(cnt);rows.append((K,cnt,B,m))
 return rows

def choose(n,a,b,L,U,maxm=288):
 best=None
 for m in range(1,maxm+1):
  if math.gcd(n,m)>1:continue
  p=plan(n,a,b,L,U,m)
  score=sum(B*max(1,B.bit_length()) for K,c,B,m in p)
  key=(score,sum(B for K,c,B,m in p),len(p),m)
  if best is None or key<best[0]:best=(key,p)
 return best[0][-1],best[1]

def solve_plan(n,a,b,p):
 out,wall=run([(n,2,a,b,K,B,m) for K,c,B,m in p]);status='FOUND' if any(x['status']=='FOUND' for x in out) else 'EMPTY' if all(x['status']=='EMPTY' for x in out) else 'LIMIT'
 return dict(status=status,cpu=sum(x['cpu'] for x in out),wall=wall,branches=len(p),positions=sum(c for K,c,B,m in p),padded=sum(B*B for K,c,B,m in p),Bsum=sum(B for K,c,B,m in p),rows=[dict(K=str(K),count=c,B=B,step=m,**o) for (K,c,B,m),o in zip(p,out)])
# Independent arithmetic progression product check, including nonunit collision cases.
rows=[]
for _ in range(600):
 p=int(nextprime(rng.randrange(100,4000)));q=int(nextprime(rng.randrange(5000,10000)));n=p*q;g=rng.randrange(2,30);a=rng.randrange(1,12);b=rng.randrange(1,12);B=1<<rng.randrange(0,5);m=rng.randrange(1,100);K=rng.randrange(0,50000);rows.append((n,g,a,b,K,B,m))
out,t=run(rows);counts={s:sum(o['status']==s for o in out) for s in ('EMPTY','FOUND','LIMIT')};exact=0
for (n,g,a,b,K,B,m),o in zip(rows,out):
 if o['status']=='EMPTY':
  v=1;x=pow(g,K,n);h=pow(g,m,n);A=pow(g,a+b*n,n)
  for _ in range(B*B):v=v*(x-A)%n;x=x*h%n
  assert v==int(o['product']) and math.gcd(v,n)==1;exact+=1
print('AP controls',counts,'exact products',exact,'wall',t,flush=True)
# True-coordinate coverage, independent residue enumeration, fresh supplied windows.
controls=[]
for i in range(120):
 p=int(nextprime(rng.randrange(2**23,2**24-1000)));q=int(nextprime(rng.randrange(2**23,2**24-1000)));n=p*q;a=rng.randrange(1,12);b=rng.randrange(1,12);K=a*p+b*q;W=rng.randrange(100,20000)
 L=K-rng.randrange(W) if i%2==0 else rng.randrange(max(0,K-100000),K+100000);U=L+W-1
 t0=time.perf_counter();m,pl=choose(n,a,b,L,U,96);setup=time.perf_counter()-t0
 allowed=set(residues(n,a,b,m));expected=sum(k%m in allowed for k in range(L,U+1));assert expected==sum(c for _,c,_,_ in pl)
 has=L<=K<=U
 if has:assert any(k<=K<k+c*m and (K-k)%m==0 for k,c,B,m in pl)
 v=solve_plan(n,a,b,pl);assert not has or v['status']!='EMPTY';controls.append(dict(has=has,status=v['status'],m=m,setup=setup,**{k:v[k] for k in ('positions','padded','Bsum','cpu','wall')}))
print('coverage controls',len(controls),'containing',sum(x['has'] for x in controls),'statuses',{s:sum(x['status']==s for x in controls) for s in ('EMPTY','FOUND','LIMIT')},flush=True)
# Exact new interval endpoints, fixed independently of the unknown factors.
starts=[
(1,1,84633509991392780916760007809967248280138840839801353604574581079450273734053547251842880180206108815822949010345774468837592925686623018168),
(3,4,293179078655961022692959970148018768822319966498729839855591951280311956172787031990236392318044369172844177053925488697761259232830601833890),
(5,6,463556825431246832656421069034317373903861548683161220789623203319629396877421883240807253207656403316838785207841126317034157653572234599305),
(7,8,633339195655801942267659011044551988739166245501294868883423091200742836678530061079888480759313710301302734153583789533514899020880959681011),
(13,17,1258167577858912699718361137084731618623523506908323597909546038642416215060973631206689694749431314223081448995474361142962254761937313826901),
(19,23,1769225014768729295035956004595679980028581940492345763134893255745048716554117206846117583313870326897163181847026111360297289944669533663174)]
targets=[]
for a,b,L in starts:
 U=L+(1<<28)-1
 t0=time.perf_counter();m,pl=choose(N,a,b,L,U);setup=time.perf_counter()-t0
 raw=solve_plan(N,a,b,plan(N,a,b,L,U,1))
 if raw['status']=='FOUND':print(raw,flush=True);break
 v=solve_plan(N,a,b,pl)
 print('target',a,b,'m',m,'residues',v['branches'],'Bsum',raw['Bsum'],v['Bsum'],'raw cpu',raw['cpu'],'filtered cpu',v['cpu'],'setup',setup,'status',raw['status'],v['status'],flush=True)
 targets.append(dict(a=a,b=b,L=str(L),U=str(U),m=m,setup=setup,raw=raw,filtered=v))
 if v['status']=='FOUND':print(v,flush=True);break
res=dict(seed=202612012207,ap_checks=600,ap_status=counts,exact_products=exact,ap_wall=t,coverage_checks=controls,targets=targets,child_peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
(root/'results.json').write_text(json.dumps(res,indent=2)+'\n')
