"""Reproduce the separately reported audit of the original upload, unchanged."""
from pathlib import Path
import hashlib,json,subprocess,time,sys,platform,ast,statistics,random
from math import isqrt,log2
import sympy,numpy
import argparse,tempfile,zipfile
PARSER=argparse.ArgumentParser(description="Replay the original uploaded experiments; requires NumPy and SymPy")
PARSER.add_argument('--archive',type=Path,default=Path(__file__).resolve().parents[2]/'artifacts/solver-strength/missing-sum-upload.zip')
PARSER.add_argument('--output',type=Path,required=True)
ARGS=PARSER.parse_args()
ZIP=ARGS.archive.resolve()
TEMP=tempfile.TemporaryDirectory(prefix='missing-sum-audit-')
SRC=Path(TEMP.name)
with zipfile.ZipFile(ZIP) as archive:
 for info in archive.infolist():
  target=(SRC/info.filename).resolve()
  if not target.is_relative_to(SRC.resolve()):
   raise ValueError('archive member escapes extraction directory')
 archive.extractall(SRC)
files=['README.md','verify.py','extract.py','wall.py','cov.py','mitm2.py','ceil2.py']
info={'scope':'Independent audit of supplied ZIP; no repository code modified','source_zip':{'filename':ZIP.name,'sha256':hashlib.sha256(ZIP.read_bytes()).hexdigest(),'bytes':ZIP.stat().st_size},'original_files':{f:{'sha256':hashlib.sha256((SRC/f).read_bytes()).hexdigest(),'bytes':(SRC/f).stat().st_size} for f in files},'environment':{'python':sys.version,'numpy':numpy.__version__,'sympy':sympy.__version__,'platform':platform.platform(),'cpu_model':next((l.split(':',1)[1].strip() for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('model name')),'unknown'),'execution_model':'CPython arbitrary precision integer arithmetic; NumPy fixed int64 arrays in original code; single-process scripts','peak_rss_measured':False},'reproductions':{}}
for f in files[1:]:
 t=time.perf_counter()
 r=subprocess.run([sys.executable,'-u',str(SRC/f)],cwd=SRC,capture_output=True,text=True,timeout=45)
 info['reproductions'][f]={'returncode':r.returncode,'elapsed_seconds':time.perf_counter()-t,'stdout':r.stdout,'stderr':r.stderr,'note':'Time includes interpreter imports and startup. verify.py has no random seed; the other experimental generators have fixed seeds.'}
# Isolate definitions so import-time experiments do not run in our benchmark.
tree=ast.parse((SRC/'extract.py').read_text())
module=ast.Module(body=[n for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef))],type_ignores=[])
env={};exec(compile(module,str(SRC/'extract.py'),'exec'),env)
primes=list(sympy.primerange(3,98)); benches=[]
for p,q in [(103,101),(1000033,1000003),(8388617,5000011)]:
 N=p*q; timings={};results={}
 for name,fn,args in [('zip_sieve',env['sieve_strategy'],(N,primes)),('zip_fermat',env['baseline_fermat'],(N,))]:
  samples=[]
  for _ in range(7):
   t=time.perf_counter();res=fn(*args);samples.append(time.perf_counter()-t)
  timings[name]={'samples_seconds':samples,'median_seconds':statistics.median(samples)};results[name]=res
 benches.append({'N':str(N),'p':p,'q':q,'both_prime':bool(sympy.isprime(p) and sympy.isprime(q)),'bits':N.bit_length(),'timings':timings,'results':results})
info['small_comparison']=benches
rng=random.Random(20261130);t=time.perf_counter()
p=int(sympy.nextprime((1<<1023)+rng.getrandbits(1023)));q=int(sympy.nextprime((1<<1023)+rng.getrandbits(1023)));N=p*q
L=isqrt(4*N);L+=L*L<4*N;U=isqrt(9*N//2);W=U-L+1
M=R=k=1;k=0
for ell in sympy.primerange(3,10000):
 if N%ell==0:continue
 chi=1 if pow(N%ell,(ell-1)//2,ell)==1 else -1
 M*=ell;R*=(ell+chi)//2;k+=1
 if M>W:break
info['direct_large_local_count']={'seed':20261130,'p':str(p),'q':str(q),'N':str(N),'N_bits':N.bit_length(),'log2_W':log2(W),'prime_count':k,'largest_prime':ell,'log2_M':log2(M),'log2_CRT_classes':log2(R),'half_table_geometric_mean_log2':log2(R)/2,'elapsed_including_prime_generation_seconds':time.perf_counter()-t,'measured':'Only prime generation and exact product/count arithmetic were executed. No CRT classes or MITM tables at this size were materialized.','comparison':'Original wall.py extrapolates about 2^836 classes at 2048 bits; direct count at this generated 2047-bit N is about 2^895.63.'}
try:env['sieve_strategy']((1<<128)+1,[3,5])
except Exception as e:info['large_array_failure']={'N':str((1<<128)+1),'type':type(e).__name__,'message':str(e)}
info['findings']=[
 {'severity':'correctness_scope','detail':'All identities are valid under their hypotheses: N=pq for distinct primes; odd primes for the mod-4 statement; ell odd prime not dividing N for residue cardinality.'},
 {'severity':'implementation','detail':'extract.sieve_strategy is not segmented. It allocates every s in the balanced interval with np.arange int64 and runs every filter over that original array.'},
 {'severity':'performance','detail':'Counts of exact square tests omit full interval array construction and every modular mask operation. This can be slower than Fermat, especially for close factors.'},
 {'severity':'complexity','detail':'The claimed fixed CRT exponent 0.41b is a linear fit to small samples, not an asymptotic result. With consecutive primes and M just above W, log2|R_M|=b/2-Theta(b/log b).'},
 {'severity':'complexity','detail':'The implemented MITM join has at most |A|(ceil(W/M_A)+1) progression candidates, plus tables and verification; its table-size geometric mean is not its runtime.'},
 {'severity':'cost_labels','detail':'ceil2.py hard-codes extrapolation and presents leading GNFS L-notation exponent as a concrete cost. These must be labelled estimates, not timings or operation/security-bit measurements.'},
 {'severity':'reproducibility','detail':'verify.py lacks a random seed despite README saying all seeds fixed. nominal bit sizes of generators differ from actual N.bit_length; print actual sizes.'},
 {'severity':'completeness','detail':'Balanced interval ceil(2sqrt(N)) <= s <= floor(sqrt(9N/2)) is complete only when q<=p<=2q. No general-semiprime completeness follows without such an assumption.'}
]
ARGS.output.write_text(json.dumps(info,indent=2)+'\n')
print(json.dumps({'audit_path':str(ARGS.output),'zip_sha256':info['source_zip']['sha256'],'script_runs':{f:{'seconds':v['elapsed_seconds'],'returncode':v['returncode']} for f,v in info['reproductions'].items()},'benchmarks':[{'bits':v['bits'],'both_prime':v['both_prime'],'medians':{n:a['median_seconds'] for n,a in v['timings'].items()}} for v in benches]},indent=2))
