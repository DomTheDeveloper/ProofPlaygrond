"""Author: Dom the Developer. Frozen synthetic generation, never an attempt."""
import hashlib,json,secrets,time
from pathlib import Path
import sympy
from sympy import isprime
H=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def strong(n,a):
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    x=pow(a,d,n)
    if x in (1,n-1):return True
    for _ in range(s-1):
        x=x*x%n
        if x==n-1:return True
    return False
def main():
    if (H/'public_corpus.json').exists():raise RuntimeError('One corpus only.')
    plan=json.loads((H/'experiment_plan.json').read_text())
    freeze=json.loads((H/'freeze_manifest.json').read_text())
    for name,digest in freeze['files'].items():assert sha(H/name)==digest
    start=time.perf_counter_ns();draws=0;rejected_pairs=0
    def prime():
        nonlocal draws
        while True:
            draws+=1
            if draws>plan['generation_candidate_cap']:raise RuntimeError('Generation cap reached.')
            p=secrets.randbits(512)|(1<<511)|1
            if not isprime(p):continue
            bases=[secrets.randbelow(p-3)+2 for _ in range(64)]
            if all(strong(p,a) for a in bases):return p,bases
    public=[];truth=[]
    while len(public)<10:
        p,pb=prime();q,qb=prime();n=p*q
        if n.bit_length()!=1024:rejected_pairs+=1;continue
        if p<q:p,q,pb,qb=q,p,qb,pb
        identity=f'synthetic_{len(public)+1:02d}'
        public.append({'id':identity,'N':str(n)})
        truth.append({'id':identity,'N':str(n),'p':str(p),'q':str(q),
                      'p_mr_bases':list(map(str,pb)),'q_mr_bases':list(map(str,qb))})
    (H/'public_corpus.json').write_text(json.dumps(public,indent=2)+'\n')
    private={'author':'Dom the Developer','primality':'probable','sympy':sympy.__version__,'records':truth}
    (H/'private_truth.json').write_text(json.dumps(private,indent=2)+'\n')
    (H/'private_truth.json').chmod(0o600)
    commitment={'author':'Dom the Developer','truth_sha256':sha(H/'private_truth.json'),
                'generation_elapsed_ns':time.perf_counter_ns()-start,'candidate_draws':draws,
                'rejected_product_bitlength_pairs':rejected_pairs}
    (H/'pre_attempt_commitment.json').write_text(json.dumps(commitment,indent=2)+'\n')
    binding={'author':'Dom the Developer','corpus_sha256':sha(H/'public_corpus.json'),
             'freeze_sha256':sha(H/'freeze_manifest.json')}
    (H/'corpus_binding.json').write_text(json.dumps(binding,indent=2)+'\n')
    print(json.dumps({'generated':10,'bits':1024,'primality':'probable','candidate_draws':draws,
                      'rejected_pairs':rejected_pairs,'generation_elapsed_ns':commitment['generation_elapsed_ns']}))
if __name__=='__main__':main()
