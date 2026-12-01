"""A bounded, N-only p-1 / Lucas p+1 / ECM portfolio.

The callable API never receives challenge labels or validation factors. Methods
return a verified proper divisor pair or ``unknown``; unsuccessful smoothness
tests are not proofs of a lower bound on the factors. The campaign CLI keeps
known-factor controls separate from the open-labelled archived targets.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
import hashlib
import json
from math import gcd, isfinite, isqrt, prod
import multiprocessing as mp
from pathlib import Path
import platform
import resource
import struct
import sys
from time import perf_counter, perf_counter_ns

RSA = Path(__file__).resolve().parents[2]
OUTPUT = RSA / 'artifacts/missing-sum-extraction'
_CACHE = {}


def _deep_size(value, seen=None):
    seen = set() if seen is None else seen
    if id(value) in seen:
        return 0
    seen.add(id(value))
    size = sys.getsizeof(value)
    if isinstance(value,dict):
        size += sum(_deep_size(k,seen)+_deep_size(v,seen) for k,v in value.items())
    elif isinstance(value,(tuple,list,set,frozenset)):
        size += sum(_deep_size(v,seen) for v in value)
    return size


class PortfolioIndex:
    """Reusable prime list and bounded chunks of lcm(1,...,B1).

    Serialized representation is a versioned JSON header followed by uint32-LE
    primes. Prime-power chunks are regenerated deterministically from that list.
    """
    def __init__(self,B1=2000,B2=20000,*,deadline=None):
        if (not isinstance(B1,int) or not isinstance(B2,int) or
                isinstance(B1,bool) or isinstance(B2,bool) or not 2<=B1<=B2<=10_000_000):
            raise ValueError('expected integer bounds 2 <= B1 <= B2 <= 10,000,000')
        started=perf_counter_ns()
        self.B1,self.B2=B1,B2
        flags=bytearray(b'\1')*(B2+1)
        flags[:2]=b'\0\0'
        for p in range(2,isqrt(B2)+1):
            if deadline is not None and perf_counter()>=deadline:
                raise TimeoutError('deadline during reusable prime-index construction')
            if flags[p]:
                flags[p*p::p]=bytes((B2-p*p)//p+1)
        self.primes=tuple(p for p in range(2,B2+1) if flags[p])
        self.stage2_start=bisect_right(self.primes,B1)
        powers=[]
        for p in self.primes[:self.stage2_start]:
            a=p
            while a<=B1//p:
                a*=p
            powers.append((p,a))
        self.chunks=tuple((part[-1][0],prod(a for _,a in part),tuple(part))
                          for j in range(0,len(powers),32)
                          if (part:=powers[j:j+32]))
        self.exponent_bits=sum(a.bit_length() for _,a in powers)
        # This is sum of per-prime-power bit lengths, not log2 of their product.
        self.exponent_product_bits=prod(a for _,a in powers).bit_length()
        header=json.dumps({'format':'portfolio-primes-v1','B1':B1,'B2':B2},sort_keys=True).encode()+b'\n'
        serialized=header+b''.join(struct.pack('<I',p) for p in self.primes)
        self.sha256=hashlib.sha256(serialized).hexdigest()
        self.serialized_bytes=len(serialized)
        self.python_graph_bytes=_deep_size((self.primes,self.chunks))
        self.build_ns=perf_counter_ns()-started
        self.uses=0


def lucas_v(parameter,exponent,n):
    """V_exponent(parameter,1) modulo n by binary doubling; exact Python ints."""
    parameter%=n
    left,right=2%n,parameter
    for bit in bin(exponent)[2:]:
        cross=(left*right-parameter)%n
        if bit=='0':
            left,right=(left*left-2)%n,cross
        else:
            left,right=cross,(right*right-2)%n
    return left


def _ring_mul(a,b,trace,n):
    """Multiply in (Z/nZ)[z]/(z^2-trace*z+1)."""
    t=a[1]*b[1]
    return ((a[0]*b[0]-t)%n,
            (a[0]*b[1]+a[1]*b[0]+trace*t)%n)


def _ring_pow(exponent,trace,n):
    result,base=(1,0),(0,1)
    while exponent:
        if exponent&1:
            result=_ring_mul(result,base,trace,n)
        exponent>>=1
        if exponent:
            base=_ring_mul(base,base,trace,n)
    return result


def _ecm_worker(connection,n,B1,B2,seed):
    try:
        from sympy.ntheory.ecm import _ecm_one_factor
        start=perf_counter()
        factor=_ecm_one_factor(n,B1=B1,B2=B2,max_curve=1,seed=seed)
        connection.send(dict(factor=int(factor) if factor is not None else None,
                             elapsed_seconds=perf_counter()-start,
                             peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss))
    except BaseException as error:
        connection.send(dict(error=type(error).__name__+': '+str(error)))
    finally:
        connection.close()


def factor_portfolio(n,*,seconds=5.0,shared=None,B1=2000,B2=20000,
                     bases=(2,3),lucas_parameters=(3,4),
                     ecm_B1=2000,ecm_B2=20000,ecm_curves=1):
    """Return a verified proper factor pair or ``unknown`` under a wall budget.

    New shared-index construction is included in the wall budget and charged
    once. Its original construction cost is also exposed when the index is
    reused. Deadline checks occur between stage-one chunks (<=32 prime powers),
    stage-two GCD batches (<=64 primes), and all ECM curves. ECM is isolated in
    a subprocess that is terminated on deadline. Small bounded Python chunks
    and subprocess cleanup can overshoot the wall target slightly.
    """
    if not isinstance(n,int) or isinstance(n,bool) or n<4:
        raise ValueError('expected Python integer N >= 4')
    if not isinstance(seconds,(int,float)) or not isfinite(seconds) or seconds<0:
        raise ValueError('seconds must be finite and nonnegative')
    if not isinstance(ecm_curves,int) or isinstance(ecm_curves,bool) or ecm_curves<0:
        raise ValueError('ecm_curves must be a nonnegative integer')
    if ecm_curves and (ecm_B1<4 or ecm_B1%2 or ecm_B2%2 or ecm_B2<=ecm_B1):
        raise ValueError('ECM requires even 4 <= B1 < B2')
    bases,parameters=tuple(bases),tuple(lucas_parameters)
    if any(not isinstance(x,int) or isinstance(x,bool) or x<2 for x in bases):
        raise ValueError('p-1 bases must be integers >= 2')
    if any(not isinstance(x,int) or isinstance(x,bool) or x<3 for x in parameters):
        raise ValueError('Lucas parameters must be integers >= 3')
    started=perf_counter_ns()
    deadline=perf_counter()+seconds
    setup_ns=build_ns=verify_ns=0
    attempts=[]
    pair=None
    source_hash=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    index_reused=False
    maximum_child_rss=0
    index=None

    def accept(divisor):
        nonlocal pair,verify_ns
        then=perf_counter_ns()
        if divisor is not None and 1<divisor<n and n%divisor==0:
            q,p=sorted((divisor,n//divisor))
            if q*p==n and q>1:
                pair=(q,p)
        verify_ns+=perf_counter_ns()-then
        return pair is not None

    def finish():
        elapsed=perf_counter_ns()-started
        online_ns=max(0,elapsed-build_ns-setup_ns-verify_ns)
        parent_rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        children_rss=max(maximum_child_rss,resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        costs={
            'model':'bit arithmetic; b=N.bit_length(), M(b)=integer multiplication cost, G(b)=gcd cost; scalar Python arithmetic',
            'T_build':{'actual_seconds':build_ns/1e9,'original_index_seconds':index.build_ns/1e9 if index else None,
                       'bound':'O(B2 log log B2) sieve word operations plus prime-power/product setup; measured serialization diagnostics included'},
            'T_setup':{'actual_seconds':setup_ns/1e9,'scope':'per-N argument/seed and optional installed ECM dependency preparation'},
            'T_online':{'actual_seconds':online_ns/1e9,
                        'bound':'Per p-1 or Lucas run O((B1 + pi(B2)*log(B2))*M(b) + (pi(B1)+pi(B2))*G(b)); C ECM curves conservatively O(C*(ecm_B1+ecm_B2)*log(ecm_B2)*M(b)) excluding small-prime setup',
                        'scope':'all attempted modular search, GCD checks, and ECM process launch/communication/cleanup; stops are not complete exclusions'},
            'T_verify':{'actual_seconds':verify_ns/1e9,'bound':'O(M(b)) per returned divisor check; no primality claim'},
            'S_index':{'serialized_bytes':index.serialized_bytes if index else 0,
                       'python_graph_bytes':index.python_graph_bytes if index else 0,
                       'bound':'O(B2 + pi(B2)*log(B2) + B1) bits, excluding Python object overhead'},
            'S_peak':{'parent_process_rss_kib':parent_rss,'children_process_rss_high_water_kib':children_rss,
                      'conservative_sum_high_waters_bytes':1024*(parent_rss+children_rss),
                      'scope':'process high-water marks may include earlier calls; their sum is a conservative bound for this sequential parent/one-child implementation, not isolated incremental memory'},
        }
        return dict(status='factor' if pair else 'unknown',pair=pair,N=str(n),bits=n.bit_length(),
                    attempts=attempts,deadline_reached=perf_counter()>=deadline,seconds_budget=seconds,
                    total_ns=elapsed,build_ns=build_ns,setup_ns=setup_ns,online_ns=online_ns,verify_ns=verify_ns,
                    index_serialized_bytes=index.serialized_bytes if index else 0,
                    index_python_graph_bytes=index.python_graph_bytes if index else 0,
                    index_sha256=index.sha256 if index else None,index_reused=index_reused,
                    index_original_build_ns=index.build_ns if index else None,
                    source_sha256=source_hash,costs=costs)

    t=perf_counter_ns()
    root=isqrt(n)
    if n%2==0:
        setup_ns+=perf_counter_ns()-t
        accept(2)
        attempts.append(dict(method='even_divisor',status='factor'))
        return finish()
    if root*root==n:
        setup_ns+=perf_counter_ns()-t
        accept(root)
        attempts.append(dict(method='perfect_square',status='factor'))
        return finish()
    setup_ns+=perf_counter_ns()-t
    if perf_counter()>=deadline:
        return finish()
    if shared is not None:
        if not isinstance(shared,PortfolioIndex):
            raise ValueError('shared must be a PortfolioIndex')
        index=shared
        B1,B2=index.B1,index.B2
        index_reused=True
    else:
        key=B1,B2
        if key in _CACHE:
            index=_CACHE[key]
            index_reused=True
        else:
            t=perf_counter_ns()
            try:
                index=PortfolioIndex(B1,B2,deadline=deadline)
            except TimeoutError:
                build_ns=perf_counter_ns()-t
                attempts.append(dict(method='index_build',status='deadline'))
                return finish()
            build_ns=perf_counter_ns()-t
            _CACHE[key]=index
    index.uses+=1

    def smooth(method,parameter):
        """Stage one then a single-extra-prime continuation with batched GCDs."""
        is_plus=method=='lucas_p_plus_1'
        t=perf_counter_ns()
        row=dict(method=method,parameter=parameter,B1=B1,B2=B2,status='unknown',
                 stage1_prime_powers=0,stage1_exponentiation_calls=0,
                 stage1_exponent_bit_work=0,stage2_primes=0,
                 stage2_gap_powers=0,gcd_calls=0,last_stage2_prime=None)
        attempts.append(row)
        initial_gcd=gcd(parameter*parameter-4 if is_plus else parameter,n)
        row['gcd_calls']+=1
        if accept(initial_gcd):
            row.update(status='factor',phase='parameter_gcd',elapsed_ns=perf_counter_ns()-t)
            return True
        value=parameter%n
        exponentiate=(lambda a,e:lucas_v(a,e,n)) if is_plus else (lambda a,e:pow(a,e,n))
        target=2 if is_plus else 1
        for last,exponent,components in index.chunks:
            if perf_counter()>=deadline:
                row.update(status='deadline',phase='stage1',elapsed_ns=perf_counter_ns()-t)
                return False
            previous=value
            value=exponentiate(value,exponent)
            row['stage1_exponentiation_calls']+=1
            row['stage1_exponent_bit_work']+=exponent.bit_length()
            row['stage1_prime_powers']+=len(components)
            row['last_stage1_prime']=last
            divisor=gcd(value-target,n)
            row['gcd_calls']+=1
            if accept(divisor):
                row.update(status='factor',phase='stage1',elapsed_ns=perf_counter_ns()-t)
                return True
            if divisor==n:
                # A batch can kill both factors; replay its individual steps.
                for p,power in components:
                    previous=exponentiate(previous,power)
                    row['stage1_exponentiation_calls']+=1
                    row['stage1_exponent_bit_work']+=power.bit_length()
                    d=gcd(previous-target,n)
                    row['gcd_calls']+=1
                    if accept(d):
                        row.update(status='factor',phase='stage1_replay',elapsed_ns=perf_counter_ns()-t)
                        return True
                row.update(status='degenerate',phase='stage1',gcd=str(n),elapsed_ns=perf_counter_ns()-t)
                return False
        row['stage1_residue']=str(value)
        row['stage1_gcd']=str(gcd(value-target,n))
        row['gcd_calls']+=1
        gaps={}
        current=(1,0) if is_plus else 1
        previous_prime=0
        product=1
        batch=[]
        for p in index.primes[index.stage2_start:]:
            if not batch and perf_counter()>=deadline:
                row.update(status='deadline',phase='stage2',elapsed_ns=perf_counter_ns()-t)
                return False
            gap=p-previous_prime
            if gap not in gaps:
                gaps[gap]=_ring_pow(gap,value,n) if is_plus else pow(value,gap,n)
                row['stage2_gap_powers']+=1
            if is_plus:
                current=_ring_mul(current,gaps[gap],value,n)
                difference=(2*current[0]+value*current[1]-2)%n
            else:
                current=current*gaps[gap]%n
                difference=(current-1)%n
            product=product*difference%n
            batch.append(difference)
            previous_prime=p
            row['stage2_primes']+=1
            row['last_stage2_prime']=p
            if len(batch)==64 or p==index.primes[-1]:
                divisor=gcd(product,n)
                row['gcd_calls']+=1
                if accept(divisor):
                    row.update(status='factor',phase='stage2',elapsed_ns=perf_counter_ns()-t)
                    return True
                if divisor==n:
                    for difference in batch:
                        row['gcd_calls']+=1
                        if accept(gcd(difference,n)):
                            row.update(status='factor',phase='stage2_replay',elapsed_ns=perf_counter_ns()-t)
                            return True
                product=1
                batch=[]
        row.update(status='completed_no_factor',phase='stage2',
                   last_stage2_state=[str(v) for v in current] if is_plus else str(current),
                   elapsed_ns=perf_counter_ns()-t)
        return False

    for base in bases:
        if perf_counter()>=deadline:
            return finish()
        if smooth('pollard_p_minus_1',base):
            return finish()
    for parameter in parameters:
        if perf_counter()>=deadline:
            return finish()
        if smooth('lucas_p_plus_1',parameter):
            return finish()
    if ecm_curves and perf_counter()<deadline:
        t=perf_counter_ns()
        try:
            import sympy
            from sympy.ntheory.ecm import _ecm_one_factor
            ecm_source=Path(sys.modules[_ecm_one_factor.__module__].__file__)
            ecm_hash=hashlib.sha256(ecm_source.read_bytes()).hexdigest()
        except ImportError as error:
            setup_ns+=perf_counter_ns()-t
            attempts.append(dict(method='ecm',status='unavailable',reason=str(error)))
            return finish()
        setup_ns+=perf_counter_ns()-t
        for curve in range(ecm_curves):
            remaining=deadline-perf_counter()
            if remaining<=0:
                break
            t=perf_counter_ns()
            seed_text=f'missing-sum-portfolio-v1|{n}|{ecm_B1}|{ecm_B2}|{curve}'
            seed=int.from_bytes(hashlib.sha256(seed_text.encode()).digest()[:8],'big')
            context=mp.get_context('fork')
            receiving,sending=context.Pipe(duplex=False)
            child=context.Process(target=_ecm_worker,args=(sending,n,ecm_B1,ecm_B2,seed))
            row=dict(method='sympy_ecm',B1=ecm_B1,B2=ecm_B2,curve_index=curve,
                     seed=seed,curves_requested=1,curves_completed=0,
                     sympy_version=sympy.__version__,implementation_sha256=ecm_hash)
            attempts.append(row)
            child.start()
            sending.close()
            child.join(max(0,deadline-perf_counter()))
            if child.is_alive():
                child.terminate()
                child.join(0.5)
                if child.is_alive():
                    child.kill()
                    child.join()
                row.update(status='deadline',elapsed_ns=perf_counter_ns()-t)
                receiving.close()
                break
            payload=receiving.recv() if receiving.poll() else {'error':f'worker exited {child.exitcode} without result'}
            receiving.close()
            row.update(payload,elapsed_ns=perf_counter_ns()-t)
            if 'error' in payload:
                row['status']='error'
                continue
            row['curves_completed']=1
            maximum_child_rss=max(maximum_child_rss,payload.get('peak_rss_kib',0))
            if accept(payload.get('factor')):
                row['status']='factor'
                return finish()
            row['status']='completed_no_factor'
    return finish()


def _write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(data,indent=2)+'\n')


def run_campaign(seconds=120.0,output=OUTPUT,inputs=None):
    inputs=Path(inputs) if inputs else OUTPUT/'rsa-values.json'
    data=json.loads(inputs.read_text())
    opened=[(name,int(row[0])) for name,row in data.items() if len(row)==1]
    opened.sort(key=lambda item:(item[0]!='280',item[1].bit_length(),item[0]))
    known=[(name,tuple(map(int,row))) for name,row in data.items() if len(row)==3]
    started=perf_counter()
    deadline=started+seconds
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
              if line.startswith('model name')),None)
    environment=dict(cpu=cpu,logical_cpus=__import__('os').cpu_count(),python=sys.version,
                     platform=platform.platform(),network_used=False,external_spend=False)
    controls=dict(environment=environment,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  archived_pair_checks=[],N_only_searches=[],synthetic_positive_controls=[])
    for label,(n,p,q) in known:
        assert 1<p<n and 1<q<n and p*q==n,(label,'archive factor product mismatch')
        controls['archived_pair_checks'].append(dict(label='RSA-'+label,N=str(n),p=str(p),q=str(q),verified=True))
    for label,n,kwargs in [
        ('p-minus-one-smooth',257*1000003,dict(B1=512,B2=2000,bases=(2,),lucas_parameters=(),ecm_curves=0)),
        ('p-plus-one-smooth',257*1000003,dict(B1=64,B2=1000,bases=(),lucas_parameters=(3,),ecm_curves=0)),
        ('ECM-small-factor',101*1000003,dict(B1=100,B2=1000,bases=(),lucas_parameters=(),ecm_B1=100,ecm_B2=1000,ecm_curves=4)),
    ]:
        result=factor_portfolio(n,seconds=3.0,**kwargs)
        controls['synthetic_positive_controls'].append(dict(label=label,result=result))
        assert result['pair'] and prod(result['pair'])==n,(label,result)
    for label,(n,p,q) in known[:2]:
        result=factor_portfolio(n,seconds=1.0)
        controls['N_only_searches'].append(dict(label='RSA-'+label,result=result,
                                              expected_pair_checked_separately=[str(min(p,q)),str(max(p,q))]))
    _write(output/'target-portfolio-controls.json',controls)
    prior=RSA/'artifacts/signed-midpoints/rsa280-special-forms.json'
    result=dict(environment=environment,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                input_sha256=hashlib.sha256(inputs.read_bytes()).hexdigest(),
                prior_context=dict(path=str(prior.relative_to(RSA)),sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
                                   already_run='RSA-280 base-2 p-1 stage1 B=1,000,000; ECM 64 curves B1=5,000 B2=50,000 seed280; no repeat credited as progress'),
                plan=dict(total_wall_budget_seconds=seconds,focus_seconds=50.0,other_target_seconds=2.0,
                          no_fermat_windows=True,stop_on_verified_archived_target_factor=True),
                target_rows=[],status='unknown',pair=None,
                interpretation='Archived open labels only, not a claim of current world status. Bounded no-factor outcomes are not impossibility certificates.')
    for label,n in opened:
        remaining=deadline-perf_counter()
        if remaining<=0:
            break
        if label=='280':
            kwargs=dict(B1=20000,B2=1000000,bases=(2,3,5),lucas_parameters=(3,4,6),
                        ecm_B1=10000,ecm_B2=100000,ecm_curves=24)
            budget=min(50.0,remaining)
        else:
            kwargs=dict(B1=2000,B2=20000,bases=(2,),lucas_parameters=(3,),
                        ecm_B1=2000,ecm_B2=20000,ecm_curves=1)
            budget=min(2.0,remaining)
        answer=factor_portfolio(n,seconds=budget,**kwargs)
        result['target_rows'].append(dict(label='RSA-'+label,result=answer))
        result['elapsed_wall_seconds']=perf_counter()-started
        result['targets_attempted']=len(result['target_rows'])
        result['completed_ecm_curves']=sum(a.get('curves_completed',0)
                                          for row in result['target_rows'] for a in row['result']['attempts'])
        if answer['pair']:
            assert prod(answer['pair'])==n
            result.update(status='factor',pair=[str(x) for x in answer['pair']],factored_label='RSA-'+label)
        _write(output/'target-portfolio.json',result)
        print(json.dumps(dict(label='RSA-'+label,status=answer['status'],seconds=answer['total_ns']/1e9,
                              attempts=len(answer['attempts']),ecm_completed=sum(a.get('curves_completed',0) for a in answer['attempts']))),flush=True)
        if answer['pair']:
            break
    result['elapsed_wall_seconds']=perf_counter()-started
    result['unattempted_labels']=['RSA-'+name for name,_ in opened[len(result['target_rows']):]]
    _write(output/'target-portfolio.json',result)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seconds',type=float,default=120.0)
    parser.add_argument('--output',type=Path,default=OUTPUT)
    parser.add_argument('--inputs',type=Path)
    args=parser.parse_args()
    report=run_campaign(args.seconds,args.output,args.inputs)
    print(json.dumps(dict(status=report['status'],targets_attempted=report.get('targets_attempted',0),
                          elapsed_wall_seconds=report['elapsed_wall_seconds'],pair=report['pair']),indent=2))
