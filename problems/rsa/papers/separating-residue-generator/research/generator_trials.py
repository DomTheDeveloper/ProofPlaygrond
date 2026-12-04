"""Replay ordinary bounded windows, complete bit ladders and an exhaustive check."""
import argparse
import hashlib
import json
import platform
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
from random import Random
from time import perf_counter

HERE = Path(__file__).resolve().parent
BITS = (32, 40, 48, 56, 64)
SEED = 0xAB14C89D
CONTROL_R, CONTROL_M, CONTROL_J = 16, 32, 2


def small_prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def sample_prime(bits, rng):
    while True:
        value = (1 << (bits - 1)) | rng.getrandbits(bits - 1) | 1
        if small_prime(value):
            return value


def fixture(bits):
    rng = Random(SEED + bits)
    while True:
        p, q = sorted((sample_prime(bits//2, rng), sample_prime(bits//2, rng)))
        if p != q and (p*q).bit_length() == bits:
            return p*q, (p, q)


def check_divisor(n, result):
    f, c = result['factor'], result['cofactor']
    if not (1 < f < n and f*c == n):
        raise AssertionError((n, f, c))
    if gcd(n, result['residue']) != f:
        raise AssertionError(('gcd', n, result))
    return sorted((f,c))


def check_nocollision(n, p, q):
    """Independently check every local difference after the blind solve."""
    if p*q != n or gcd(p, q) != 1:
        raise ValueError('invalid control labels')
    count = sum(CONTROL_R // a for a in range(1, CONTROL_R+1))
    local = []
    for prime in (p,q):
        babies = {pow(2,i,prime):i for i in range(CONTROL_M)}
        if len(babies) != CONTROL_M or pow(2,CONTROL_M,prime)==1:
            raise AssertionError('unexpected local order collision')
        hits = set()
        centers = {k:1+isqrt(4*k*n-1) for k in range(1,CONTROL_R+1)}
        base_n = pow(2,n % (prime-1),prime)
        strides = [pow(2,(-CONTROL_M*j) % (prime-1),prime) for j in range(CONTROL_J)]
        shifts = {ab:pow(2,(-c) % (prime-1),prime) for ab,c in centers.items()}
        for a in range(1,CONTROL_R+1):
            for b in range(1,CONTROL_R//a+1):
                start = pow(base_n,a,prime) * pow(2,b,prime) * shifts[a*b] % prime
                for j, stride in enumerate(strides):
                    giant = start*stride%prime
                    if giant in babies:
                        hits.add((a,b,j,babies[giant]))
        local.append(hits)
    return dict(differences=count*CONTROL_J*CONTROL_M,
                proper_local_matches=len(local[0]^local[1]),global_matches=len(local[0]&local[1]))


def controls(path):
    from collision_generator import harvey_window
    source=path.read_bytes()
    results=[]
    for item in json.loads(source):
        n=int(item['N'],0)
        if n.bit_length()>8192:
            continue
        if (4*CONTROL_R*CONTROL_M)**2*CONTROL_R*(CONTROL_J-1)**2>=n:
            raise ValueError('j cap is not active for every pair')
        start=perf_counter()
        result=harvey_window(n,CONTROL_R,CONTROL_M,base=2,j_cap=CONTROL_J)
        seconds=perf_counter()-start
        routed_start=perf_counter()
        routed=harvey_window(n,CONTROL_R,CONTROL_M,base=2,j_cap=CONTROL_J,route=True)
        routed_seconds=perf_counter()-routed_start
        p,q=(int(x,0) for x in item['labels'])
        verification=check_nocollision(n,p,q)
        if result['status']=='factor':
            if check_divisor(n,result)!=sorted((p,q)):
                raise AssertionError('control label mismatch')
        elif (result['status']!='no_factor' or verification['proper_local_matches'] or
                verification['global_matches'] or result['full_window']):
            raise AssertionError((result,verification))
        root_gcd = gcd(pow(2,n-1,n)-1,n)
        if routed['status']!='no_factor' or root_gcd!=1:
            raise AssertionError((n,routed,root_gcd))
        results.append(dict(bits=n.bit_length(),rep=item['rep'],N_hex=hex(n),
                            routed_seconds=round(routed_seconds,6),routed=routed,
                            seconds=round(seconds,6),result=result,verification=verification))
        print(f'completed bounded control {n.bit_length()} bits, repetition {item["rep"]}',flush=True)
    return dict(input_name=path.name,input_sha256=hashlib.sha256(source).hexdigest(),
                parameters=dict(r=CONTROL_R,m=CONTROL_M,base=2,j_cap=CONTROL_J),rows=results)


def verify_window_evidence(n, base, r, m, result):
    labels = check_divisor(n,result)
    method = result['method']
    if method == 'partial_collision':
        a,b,j,i = (result[k] for k in ('a','b','j','i'))
        if not 0 < a*b <= r or not 0 <= i < m or not 0 <= j:
            raise AssertionError(result)
        center = 1+isqrt(4*a*b*n-1)
        key = pow(base,a*n+b-center-j*m,n)
        witness = (key - pow(base,i,n)) % n
        if result['residue'] != witness or gcd(witness,n) != result['factor']:
            raise AssertionError(result)
    if method == 'integer_discriminant':
        a,b,j,i = (result[k] for k in ('a','b','j','i'))
        center = 1+isqrt(4*a*b*n-1)
        u = center+j*m+i
        delta = u*u-4*a*b*n
        if u != result['weighted_sum'] or delta < 0 or isqrt(delta)**2 != delta:
            raise AssertionError(result)
    return labels


def direct_checks():
    from collision_generator import harvey_window
    primes = [p for p in range(5,160) if small_prime(p)]
    methods = Counter()
    examples = {}
    pairs = 0
    r,m = 9,4
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            if q>2*p:
                break
            n=p*q
            if p*p*r<n:
                raise AssertionError('ratio promise failed')
            for base in range(2,n):
                result=harvey_window(n,r,m,base=base)
                if result['status']=='order_too_small':
                    continue
                if result['status']!='factor' or verify_window_evidence(n,base,r,m,result)!=[p,q]:
                    raise AssertionError((p,q,result))
                method=result['method']
                methods[method]+=1
                examples.setdefault(method,dict(n=n,base=base,result=result))
                break
            else:
                raise AssertionError(n)
            pairs+=1
    return dict(r=r,m=m,pairs=pairs,methods=dict(methods),examples=examples)


def complete_runs():
    from generator_preprocess import generate
    statuses, stages = Counter(), Counter()
    start=perf_counter()
    for n in range(2,20001):
        result=generate(n)
        is_prime=small_prime(n)
        if is_prime:
            if result['status']!='prime':
                raise AssertionError((n,result))
        else:
            if result['status']!='factor':
                raise AssertionError((n,result))
            check_divisor(n,result)
        statuses[result['status']]+=1
        stages[result['stage']]+=1
    exhaustive=dict(lower=2,upper=20000,counts=dict(statuses),stages=dict(stages),
                    seconds=round(perf_counter()-start,6))
    ladder=[]
    for bits in BITS:
        n,(p,q)=fixture(bits)
        start=perf_counter()
        result=generate(n)
        seconds=perf_counter()-start
        if result['status']!='factor' or check_divisor(n,result)!=[p,q]:
            raise AssertionError((n,result))
        ladder.append(dict(bits=bits,seed=SEED+bits,n=n,p=p,q=q,result=result,seconds=round(seconds,6)))
        print(f'completed {bits}-bit solver in {seconds:.2f} seconds',flush=True)
    rare = []
    for n in (22369621,441650591):
        result = generate(n)
        check_divisor(n,result)
        rare.append(dict(n=n,result=result))
    return dict(exhaustive=exhaustive,direct_window=direct_checks(),ladder=ladder,
                order_refinement_examples=rare,
                labels='Trial division for every small classification and each 16–32-bit prime used to create the bit ladder.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=('bounded','complete'))
    parser.add_argument('--controls',type=Path,default=HERE/'orbit_controls.json')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    import flint
    if args.mode=='bounded':
        data=controls(args.controls)
    else:
        data=complete_runs()
    args.output.write_text(json.dumps(dict(python=platform.python_version(),python_flint=flint.__version__,**data),indent=2)+'\n')


if __name__=='__main__':
    main()
