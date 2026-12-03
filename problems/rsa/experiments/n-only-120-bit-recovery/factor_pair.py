#!/usr/bin/env python3
"""Bounded public RSA-280 N-only factor recovery experiment.

All solvers accept N, and public resource limits, not hidden factors. Seeded
hidden-factor controls are generated in the harness and used ONLY for independent
verification after solvers stop. Standard algorithms; no novel runtime claim.
"""
from __future__ import annotations
import argparse, hashlib, json, math, random, resource, time
from collections import Counter
import numpy as np
from sympy import isprime, nextprime, primerange, sqrt_mod

RSA280 = int(''.join([
'1790707753365795418841729699379193276395981524363782327873718589639655966058',
'5783742549640396449103593468573113599487089842785784500698716853446786525536',
'5503525160280656363736307175332772875499505341538927978510751699922197178159',
'7724733184279534477239566789173532366357270583106789',
]))
SEED = 202612030621


def check_factor(n, d):
    if d is None or not (1 < int(d) < n): return None
    d=int(d)
    if n % d: return None
    q=n//d
    if d*q != n or n//d != q or n%q: raise ArithmeticError('independent product/division mismatch')
    return (min(d,q),max(d,q))


def fermat(n, steps=5000):
    t0=time.perf_counter()
    if n % 2 == 0: return 2, dict(steps=0,sec=time.perf_counter()-t0)
    a=math.isqrt(n)
    if a*a<n:a+=1
    for i in range(steps):
        b2=a*a-n
        b=math.isqrt(b2)
        if b*b==b2:
            d=a-b
            v=check_factor(n,d)
            if v: return v[0],dict(steps=i+1,sec=time.perf_counter()-t0)
        a+=1
    return None,dict(steps=steps,sec=time.perf_counter()-t0)


def pollard_p1(n,B=30000,base=2):
    t0=time.perf_counter(); a=base%n; npr=0
    for p in primerange(2,B+1):
        e=p
        while e*p <= B: e*=p
        a=pow(a,e,n)
        npr+=1
        if npr%100==0:
            d=math.gcd(a-1,n)
            if check_factor(n,d):return d,dict(primes=npr,bound=B,sec=time.perf_counter()-t0)
    d=math.gcd(a-1,n)
    return d if check_factor(n,d) else None,dict(primes=npr,bound=B,sec=time.perf_counter()-t0)


def rho_brent(n, budget=100000,seed=1):
    t0=time.perf_counter()
    if n%2==0:return 2,dict(iterations=0,sec=time.perf_counter()-t0)
    x=2+seed; y=x; c=seed*2+1; iterations=0
    # Periodic gcd; accounting includes each x->x²+c modulo n step.
    while iterations<budget:
        z=1
        for _ in range(min(64,budget-iterations)):
            x=(x*x+c)%n
            y=(y*y+c)%n; y=(y*y+c)%n
            z=z*(x-y)%n
            iterations+=1
        d=math.gcd(z,n)
        if d==n: # restart without concealing the consumed work
            c+=2; x+=1; y=x
        elif check_factor(n,d):
            return d,dict(iterations=iterations,sec=time.perf_counter()-t0)
    return None,dict(iterations=iterations,sec=time.perf_counter()-t0)


def roots_powers(n,p,max_mod):
    # Y = x² - n. For odd p, all lifted square roots are simple.
    if p == 2:
        # Hensel lifting for the two-adic root tree: at most four roots
        # for odd n once modulus >= 8. No exponential residue enumeration.
        old_mod=1
        roots=[0]
        modulus=2
        while modulus<=max_mod:
            roots=[r+t*old_mod for r in roots for t in (0,1)
                   if ((r+t*old_mod)**2-n)%modulus==0]
            if not roots: break
            yield modulus,roots
            old_mod=modulus
            modulus*=2
        return
    z=sqrt_mod(n,p,all_roots=True)
    if not z:return
    roots=[int(v) for v in z]
    pe=p
    yield pe,roots
    while pe*p<=max_mod:
        lifted=[]
        for r in roots:
            c=((r*r-n)//pe)%p
            h=(-c*pow(2*r,-1,p))%p
            lifted.append(r+h*pe)
        pe*=p
        roots=lifted
        yield pe,roots


def qs(n, B=1000, blocks=9, block_len=16384, max_power=32768,
       log_slack=6.0, max_relations=140):
    """Single-polynomial smooth-relation sieve. Explicit costs, no hidden-factor hints.

    x=ceil(sqrt(n))+t. Sieve x²-n with p-adic root masks. Each fully
    smooth relation creates an F2 parity vector. Dependencies give X²=Y² mod N.
    This is standard QS-style congruence of squares, not optimized QS/GNFS.
    """
    t0=time.perf_counter(); setup_t0=t0; ps=[]; root_rows=[]; gcd_found=None
    for pp in primerange(2,B+1):
        p=int(pp)
        if n%p==0:
            gcd_found=p; break
        rows=list(roots_powers(n,p,max_power))
        if not rows:continue
        ps.append(p)
        for pe, rr in rows:
            for r in set(rr): root_rows.append((pe,int(r),math.log(p)))
    setup=time.perf_counter()-setup_t0
    if gcd_found:
        return gcd_found,dict(phase='small_prime',seconds=time.perf_counter()-t0,setup_sec=setup,prime_base=len(ps),relations=0)
    ps_index={p:i for i,p in enumerate(ps)}
    a=math.isqrt(n); a+=(a*a<n)
    basis={}; relations=[]; tested=0; smooths=0; dependencies=0
    sieve_time=0; trial_time=0; matrix_time=0; remainder_time=0
    full_scanned=0; total_cands=0
    for blk in range(blocks):
        lo=a+blk*block_len
        st=time.perf_counter()
        scores=np.zeros(block_len,dtype=np.float64)
        for pe,r,weight in root_rows:
            offset=(r-lo)%pe
            if offset<block_len:scores[offset::pe]+=weight
        vals=np.arange(block_len,dtype=np.float64)
        # Numerically stable approximation of log((lo+i)^2-n), via integer bit lengths
        # on the two endpoints followed by interpolation for the sieve *threshold* only.
        sLo=max(1,lo*lo-n); sHi=max(1,(lo+block_len-1)**2-n)
        threshold=np.linspace(math.log(sLo),math.log(sHi),block_len)-log_slack
        indices=np.nonzero(scores>=threshold)[0]
        sieve_time+=time.perf_counter()-st
        total_cands+=len(indices)
        for i in indices:
            st=time.perf_counter(); x=lo+int(i); y=x*x-n; tested+=1
            if y==0: # Exact square root case
                d=check_factor(n,x)
                if d:return d[0],dict(phase='square',seconds=time.perf_counter()-t0)
                continue
            if y<0: raise ArithmeticError('unexpected negative y')
            exps=[]; parity=0; rest=y
            for pos,p in enumerate(ps):
                if rest==1:break
                if rest%p==0:
                    e=0
                    while rest%p==0:rest//=p; e+=1
                    exps.append((pos,e))
                    if e%2:parity ^= 1<<pos
            trial_time+=time.perf_counter()-st
            if rest!=1:continue
            smooths+=1
            st=time.perf_counter()
            irel=len(relations);relations.append((x,exps))
            vector=parity; combo=1<<irel
            while vector:
                j=vector.bit_length()-1
                if j in basis:
                    oldvec,oldcombo=basis[j]
                    vector^=oldvec;combo^=oldcombo
                else:
                    basis[j]=(vector,combo);break
            if vector==0:
                dependencies+=1
                X=1; exp_total=Counter()
                for j in range(len(relations)):
                    if (combo>>j)&1:
                        rx,ex=relations[j]
                        X=X*rx%n
                        for idx,e in ex:exp_total[idx]+=e
                if any(e%2 for e in exp_total.values()):raise AssertionError('non-square dependence')
                Y=1
                for idx,e in exp_total.items():Y=Y*pow(ps[idx],e//2,n)%n
                if (X*X-Y*Y)%n:raise AssertionError('invalid modular square relation')
                for d in (math.gcd(X-Y,n),math.gcd(X+Y,n)):
                    if check_factor(n,d):
                        matrix_time+=time.perf_counter()-st
                        return d,dict(phase='congruence',seconds=time.perf_counter()-t0,
                                      setup_sec=setup,blocks=blk+1,source_positions=(blk+1)*block_len,
                                      base_size=len(ps),root_progressions=len(root_rows),
                                      score_candidates=total_cands,exact_smoothness_tests=tested,
                                      relations=smooths,dependencies=dependencies,
                                      sieve_sec=sieve_time,exact_trial_sec=trial_time,
                                      dependency_sec=matrix_time,sieved_payload_bytes=int(block_len*8),
                                      relation_count=len(relations))
            matrix_time+=time.perf_counter()-st
            if smooths>=max_relations:break
        full_scanned+=(block_len)
        if smooths>=max_relations:break
    return None,dict(phase='budget',seconds=time.perf_counter()-t0,setup_sec=setup,
                     blocks=blk+1,source_positions=full_scanned,base_size=len(ps),
                     root_progressions=len(root_rows),score_candidates=total_cands,
                     exact_smoothness_tests=tested,relations=smooths,
                     dependencies=dependencies,sieve_sec=sieve_time,exact_trial_sec=trial_time,
                     dependency_sec=matrix_time,sieved_payload_bytes=int(block_len*8),relation_count=len(relations))


def blind_prime(bits,rng):
    lo=1<<(bits-1);x=lo|rng.getrandbits(bits-1)|1
    return int(nextprime(x))


def controls(seed):
    rng=random.Random(seed); out=[]
    for width in [56,64,72,80]:
        for rep in range(2):
            p=blind_prime(width//2,rng);q=blind_prime(width//2,rng)
            if p==q:q=int(nextprime(q+2))
            out.append((f'blind_balanced_{width}_{rep}',p,q))
    p=blind_prime(48,rng);q=int(nextprime(p+2*rng.randrange(1,100)))
    out.append(('blind_near_96',p,q))
    # Smooth subgroup order is a deliberately favorable, *separately labelled* control.
    smalls=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
    for attempt in range(12000):
        v=2
        while v.bit_length()<46:v*=rng.choice(smalls)
        if v.bit_length() > 50:continue
        p=v+1
        if p.bit_length()==47 and isprime(p):break
    else:
        raise RuntimeError('smooth-control generation exhausted')
    q=blind_prime(p.bit_length(),rng)
    if q==p:q=int(nextprime(q+2))
    out.append(('constructed_smooth_p_minus_1',p,q))
    return out


def run_one(label,n, expected=None, large=False):
    result={'case':label,'n_bits':n.bit_length(),'digits':len(str(n)),'n_sha256':hashlib.sha256(str(n).encode()).hexdigest()}
    experiments=[]
    suite=[('fermat',fermat,dict(steps=15000 if not large else 12000)),
           ('pollard_p_minus_1',pollard_p1,dict(B=16000 if not large else 40000)),
           ('pollard_rho',rho_brent,dict(budget=60000 if not large else 120000)),
           ('sieve_congruences',qs,dict(B=1200 if not large else 900,blocks=10 if not large else 3,
                                       block_len=16384,max_power=65536,
                                       log_slack=7,max_relations=160))]
    for name,fun,kw in suite:
        try:
            d,metrics=fun(n,**kw)
            verified=check_factor(n,d)
            if verified and expected:
                assert verified == tuple(sorted(expected)),'false factor comparison'
            row={'name':name,'outcome':'factor' if verified else 'budget', 'metrics':metrics}
            if verified:row['factors']=[str(verified[0]),str(verified[1])]
        except Exception as exc:
            row={'name':name,'outcome':'error','error':repr(exc)}
        experiments.append(row)
    result['methods']=experiments
    result['any_recovered']=any(x['outcome']=='factor' for x in experiments)
    result['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return result


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--output',default='/mnt/data/rsa280_recovery_results.json')
    arg.add_argument('--only-challenge',action='store_true')
    a=arg.parse_args()
    assert RSA280.bit_length()==928 and len(str(RSA280))==280
    tic=time.perf_counter(); data={'seed':SEED,'rsa280':str(RSA280),'rsa280_sha256':hashlib.sha256(str(RSA280).encode()).hexdigest(),
      'methodology':'Deterministic local bounded algorithms; hidden control factors known only to post-run harness; non-prime arithmetic factors independently division/product checked.',
      'source_commit':'48947439a6b0b85183cc118e3de6af63b142fbde', 'cases':[]}
    if not a.only_challenge:
        t=time.perf_counter(); cs=controls(SEED);data['control_generation_sec']=time.perf_counter()-t
        for label,p,q in cs:
            n=p*q
            ans=run_one(label,n,expected=(p,q))
            ans['verification']={'product_and_division':'passed' if ans['any_recovered'] else 'not_applicable',
                                 'control_primality':bool(isprime(p) and isprime(q)),
                                 'hidden_factors_exposed_to_solvers':False}
            data['cases'].append(ans)
            print(label,n.bit_length(),[(r['name'],r['outcome'],round(r.get('metrics',{}).get('seconds',r.get('metrics',{}).get('sec',0)),3)) for r in ans['methods']],flush=True)
    challenge=run_one('rsa_280',RSA280,large=True)
    data['cases'].append(challenge)
    data['total_sec']=time.perf_counter()-tic
    with open(a.output,'w') as f:json.dump(data,f,indent=2)
    print('RSA280',[(r['name'],r['outcome'],r.get('metrics')) for r in challenge['methods']],flush=True)
    print('OUTPUT',a.output,'TOTAL',data['total_sec'])

if __name__=='__main__':main()

# Public API. Factoring is heuristic and bounded; None is a legitimate outcome.
# Only N is passed to any routine; no hidden p/q, prefix, or factor gap is used.
def getPairWithReport(N, effort='bounded'):
    """Attempt to recover (p,q) with p >= q from a positive integer N.

    This is a bounded classical factoring attempt, not a polynomial-time
    factorizer. Never returns unverified candidates. Returns (None, report)
    if the prescribed budgets are exhausted.
    """
    n=int(N)
    if n<4:
        return None, {'reason':'N<4'}
    report={'n_bits':n.bit_length(),'effort':effort,'attempts':[]}
    if effort not in ('bounded','expanded'):
        raise ValueError('effort must be bounded or expanded')
    def attempt(name,func,**kw):
        t=time.perf_counter()
        d,record=func(n,**kw)
        pair=check_factor(n,d)
        report['attempts'].append({'name':name,'elapsed_s':time.perf_counter()-t,'details':record,'verified':bool(pair)})
        if pair:
            return tuple(reversed(pair))  # p >= q
        return None
    if n%2==0:
        return (n//2,2), {'reason':'even factor','verified':(n//2)*2==n}
    nroot=math.isqrt(n)
    if nroot*nroot==n:
        return (nroot,nroot), {'reason':'perfect square','verified':True}
    for name,func,settings in [
        ('Fermat',fermat,dict(steps=10000)),
        ('Pollard_p_minus_1',pollard_p1,dict(B=40000)),
        ('Pollard_rho',rho_brent,dict(budget=120000))]:
        recovered=attempt(name,func,**settings)
        if recovered:return recovered,report
    width=n.bit_length()
    if width<=96:B,blocks=8000,300
    elif width<=104:B,blocks=20000,450
    elif width<=120:B,blocks=35000,1200
    elif width<=128:B,blocks=100000,2500
    else:B,blocks=900,3 # deliberate small budget for enormous public targets
    if effort=='expanded' and width<=128:
        blocks*=2
    recovered=attempt('root_sieved_QS_relations',qs,B=B,blocks=blocks,
                      block_len=16384,max_power=524288,log_slack=9,max_relations=6000)
    return recovered,report


def getPair(N):
    """Return verified (p,q) with p >= q or None after a bounded N-only attempt."""
    return getPairWithReport(N)[0]
