"""Author: Dom the Developer. Fixed generated corpus only; no target input."""
import hashlib,json,math,sys,time
from pathlib import Path
H=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    start=time.perf_counter_ns()
    if len(sys.argv)!=2 or not sys.argv[1].isdigit():raise ValueError('Only fixed corpus index0..9.')
    index=int(sys.argv[1])
    if not 0<=index<10:raise ValueError('Only fixed corpus index0..9.')
    if (H/'truth_exposed.marker').exists():raise RuntimeError('No attempts after truth exposure.')
    freeze=json.loads((H/'freeze_manifest.json').read_text())
    allowed={'experiment_plan.json','generate_corpus.py','corpus_worker.py','run_attempts.py','verify_results.py'}
    assert set(freeze['files'])==allowed
    for name,digest in freeze['files'].items():assert sha(H/name)==digest
    binding=json.loads((H/'corpus_binding.json').read_text())
    assert binding['freeze_sha256']==sha(H/'freeze_manifest.json')
    assert binding['corpus_sha256']==sha(H/'public_corpus.json')
    rows=json.loads((H/'public_corpus.json').read_text());assert len(rows)==10
    plan=json.loads((H/'experiment_plan.json').read_text())
    assert plan['prefix_terms']==18080 and plan['candidates_per_multiplier']==4096
    Ms=[1,2,3,5,6,7,10,11,13,15,17,21,30,35,42,70,105,210,357,3570]
    assert plan['multipliers']==Ms
    row=rows[index];n=int(row['N']);assert n.bit_length()==1024
    deadline=start+2_000_000_000
    counts={'prefix_products':0,'discriminant_candidates':0,'isqrt_calls':0,'gcd_calls':0,'square_hits':0}
    windows=[]
    def expired():return time.perf_counter_ns()>=deadline
    def emit(kind,status=None,factor=None,method=None):
        result={'kind':kind,'author':'Dom the Developer','id':row['id'],'N':row['N'],
                'counts':dict(counts),'windows':windows,'elapsed_ns':time.perf_counter_ns()-start,
                'status':status,'factor':str(factor) if factor else None,'method':method}
        print(json.dumps(result),flush=True)
    def done(status,factor=None,method=None):emit('final',status,factor,method)
    if n%2==0:done('factor_found',2,'even');return
    r=math.isqrt(n);counts['isqrt_calls']+=1
    if r*r==n:done('factor_found',r,'square');return
    acc=1
    for j in range(1,18081):
        if j%64==0 and expired():done('internal_deadline');return
        acc=acc*j%n;counts['prefix_products']+=1
    g=math.gcd(n,acc);counts['gcd_calls']+=1
    if 1<g<n:done('factor_found',g,'factorial_prefix');return
    emit('progress','prefix_finished')
    for M in Ms:
        if expired():done('internal_deadline');return
        g=math.gcd(M,n);counts['gcd_calls']+=1
        if 1<g<n:done('factor_found',g,'multiplier_gcd');return
        constant=4*M*n
        s=math.isqrt(constant);counts['isqrt_calls']+=1
        s+=s*s<constant
        s+=(s%2)!=((M+1)%2)
        window={'M':M,'start_S':str(s),'tested':0};windows.append(window)
        delta=s*s-constant
        for j in range(4096):
            if j%64==0 and expired():done('internal_deadline');return
            d=math.isqrt(delta);counts['isqrt_calls']+=1
            counts['discriminant_candidates']+=1;window['tested']+=1
            if d*d==delta:
                counts['square_hits']+=1
                assert (s+d)%2==0
                x,y=(s+d)//2,(s-d)//2
                assert x*y==M*n
                for root in (x,y):
                    g=math.gcd(n,root);counts['gcd_calls']+=1
                    if 1<g<n and n%g==0:done('factor_found',g,'shared_discriminant');return
            delta+=4*s+4;s+=2
        emit('progress','multiplier_finished')
    done('no_factor_within_frozen_budget')
if __name__=='__main__':main()
