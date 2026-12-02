#!/usr/bin/env python3
"""Fixed complete-domain affine recovery audit and preliminary timings.
Public byline: Dom the Developer. No target-input command line.
"""
from pathlib import Path
from math import isqrt
import argparse,ast,cProfile,hashlib,json,platform,pstats,random,statistics,time
import affine_recovery as affine
import box_baselines as boxes

HERE=Path(__file__).resolve().parent
DEFAULT_OUTPUT=HERE.parents[1]/'artifacts/reverse-route-speed/affine/affine-speed-audit.json'
REPETITIONS=7

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def fixed_cases():
    sieve=bytearray(b'\1')*1024;sieve[:2]=b'\0\0'
    for p in range(2,isqrt(1023)+1):
        if sieve[p]:sieve[p*p::p]=b'\0'*((1023-p*p)//p+1)
    cases=[]
    for n in range(3,11):
        primes=[p for p in range(1<<(n-1),1<<n)if sieve[p]]
        for j,q in enumerate(primes):
            for p in primes[j+1:]:cases.append((n,p*q,(p,q)))
    return cases

def box_instrumented(N):return boxes.solve_instrumented(N)[0]

def mathematical_port_matches():
    original=ast.parse((HERE/'original/audit_n_only_boxes.py').read_text())
    port=ast.parse((HERE/'box_baselines.py').read_text())
    old=next(x for x in original.body if isinstance(x,ast.FunctionDef)and x.name=='recover_bounded')
    new=next(x for x in port.body if isinstance(x,ast.FunctionDef)and x.name=='solve_instrumented')
    dump=lambda body:ast.dump(ast.Module(body=body,type_ignores=[]),include_attributes=False)
    return dump(old.body[1:])==dump(new.body[1:])

def profile(function,cases):
    profiler=cProfile.Profile();profiler.enable()
    for _,N,_ in cases:function(N)
    profiler.disable();data=pstats.Stats(profiler);rows=[]
    for (filename,line,name),(primitive,total,own,cumulative,_)in data.stats.items():
        rows.append(dict(file=Path(filename).name,line=line,function=name,
                         primitive_calls=primitive,total_calls=total,
                         self_seconds=own,cumulative_seconds=cumulative))
    rows.sort(key=lambda x:x['cumulative_seconds'],reverse=True)
    return dict(total_seconds=data.total_tt,total_calls=data.total_calls,functions=rows[:16])

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=DEFAULT_OUTPUT)
    args=parser.parse_args();cases=fixed_cases()
    methods={'box_instrumented':box_instrumented,'box_without_counters':boxes.solve,
             'affine_direct':affine.solve,'trial_plain':affine.trial_plain,
             'trial_refined':affine.trial_refined}
    digest=hashlib.sha256();work_rows=[]
    for n,N,expected in cases:
        direct_work,box_work,plain_work,refined_work={},{},{},{}
        for function in methods.values():assert function(N)==expected
        assert affine.solve(N,direct_work)==expected
        assert boxes.solve(N,box_work)==expected
        assert affine.trial_plain(N,plain_work)==expected
        assert affine.trial_refined(N,refined_work)==expected
        work_rows.append(dict(factor_bits=n,N=N,direct=direct_work,boxes=box_work,
                              trial_plain=plain_work,trial_refined=refined_work))
        digest.update(f'{N},{expected[0]},{expected[1]}\n'.encode())
    assert len(cases)==4042 and mathematical_port_matches()

    # Exercise empty cases, squares and several-factor integers, while
    # retaining the narrower public equal-width prime-pair theorem.
    broad_checks=0;broad_digest=hashlib.sha256()
    for N in range(15,1<<14,2):
        answer=affine.solve(N);counted=affine.solve(N,{})
        control=affine.trial_refined(N)
        assert counted==answer
        assert(answer is None)==(control is None)
        if answer is not None:
            p,q=answer;n=(N.bit_length()+1)//2
            assert p*q==N and 1<<(n-1)<=q<=p<1<<n
        broad_digest.update(f'{N}:{answer}\n'.encode());broad_checks+=1
    invalid_checks=0
    for N in [None,True,False,15.0,-15,0,14,16,1<<32,(1<<32)+1]:
        for function in [affine.solve,affine.trial_plain,affine.trial_refined]:
            try:function(N)
            except ValueError:invalid_checks+=1
            else:raise AssertionError(('accepted invalid input',function.__name__,N))

    samples={name:[[]for _ in cases]for name in methods}
    total_samples={name:[]for name in methods};names=list(methods)
    for repeat in range(REPETITIONS):
        order=list(range(len(cases)));random.Random(0xAFF1CE+repeat).shuffle(order)
        rotated=names[repeat%len(names):]+names[:repeat%len(names)]
        for name in rotated:
            function=methods[name];total=0
            for i in order:
                N=cases[i][1];begin=time.perf_counter_ns();function(N)
                elapsed=time.perf_counter_ns()-begin
                samples[name][i].append(elapsed);total+=elapsed
            total_samples[name].append(total)
    rows=[]
    for n in range(3,11):
        indices=[i for i,case in enumerate(cases)if case[0]==n]
        work=[work_rows[i]for i in indices]
        row={'factor_bits':n,'cases':len(indices),'all_recovered':True}
        for name in names:
            latencies=[statistics.median(samples[name][i])for i in indices]
            row[name+'_median_us']=statistics.median(latencies)/1000
        for field in ['prefixes_built','candidate_rows','exact_product_checks']:
            row['direct_mean_'+field]=statistics.mean(w['direct'][field]for w in work)
            row['direct_max_'+field]=max(w['direct'][field]for w in work)
        row['old_mean_count_queries']=statistics.mean(w['boxes']['count_queries']for w in work)
        row['old_mean_exact_product_checks']=statistics.mean(w['boxes']['exact_product_checks']for w in work)
        row['trial_plain_mean_checks']=statistics.mean(w['trial_plain']['quotient_checks']for w in work)
        row['trial_refined_mean_checks']=statistics.mean(w['trial_refined']['quotient_checks']for w in work)
        rows.append(row);print(json.dumps(row),flush=True)
    report={
        'public_byline':'Dom the Developer','all_verified':True,
        'domain':'Every distinct pair of odd primes of the same n-bit length, n=3..10.',
        'N_only_recoveries':len(cases),'input_sha256':digest.hexdigest(),
        'broad_odd_integer_checks':broad_checks,
        'broad_checks_range':'Every odd N from 15 through 16383 inclusive.',
        'broad_checks_sha256':broad_digest.hexdigest(),
        'invalid_input_checks':invalid_checks,
        'original_mathematical_AST_unchanged_in_instrumented_port':mathematical_port_matches(),
        'timing_protocol':{
            'kind':'Preliminary local complete-domain timings, not independent held-out evaluation.',
            'repetitions':REPETITIONS,
            'method_order':'Cyclic rotation between repetitions.',
            'input_order':'Identical deterministic shuffled order per method within each repetition.',
            'reported_latency':'Median across cases of each case median over seven calls.',
            'included':'Input guard, N-only bounds, all per-input inverses, search, exact product or quotient check.',
            'excluded':'Dataset generation, correctness comparisons, profiling, stats collection, interpreter/module startup.',
            'precomputation':'No cache or inverse lookup table in the selected affine solver.'},
        'rows':rows,
        'complete_dataset_median_ms':{name:statistics.median(total_samples[name])/1e6 for name in names},
        'complete_dataset_totals_ms_each_repetition':{name:[x/1e6 for x in total_samples[name]]for name in names},
        'total_work':{
            'direct_candidate_rows':sum(w['direct']['candidate_rows']for w in work_rows),
            'direct_exact_product_checks':sum(w['direct']['exact_product_checks']for w in work_rows),
            'old_count_queries':sum(w['boxes']['count_queries']for w in work_rows),
            'old_witness_queries':sum(w['boxes']['witness_queries']for w in work_rows),
            'old_exact_product_checks':sum(w['boxes']['exact_product_checks']for w in work_rows),
            'direct_count_queries':0,'direct_witness_queries':0},
        'profiles':{'box_instrumented':profile(box_instrumented,cases),'affine_direct':profile(affine.solve,cases)},
        'environment':{'python':platform.python_version(),'implementation':platform.python_implementation(),
                       'platform':platform.platform()},
        'source_hashes':{str(path.relative_to(HERE)):sha(path)for path in [HERE/'affine_recovery.py',
            HERE/'box_baselines.py',Path(__file__).resolve(),HERE/'original/audit_n_only_boxes.py',
            HERE/'original/affine_count.py',HERE/'original/affine_minimum.py']},
        'limitations':[
            'The selected algorithm is still exponential in factor bit length.',
            'The affine method can beat the original boxes while losing to trial division.',
            'Kernel speed and lower operation counts do not substitute for full measured runtime.',
            'No 4096-bit recovery, large cryptographic target, or polynomial factoring result is claimed.']}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'all_verified':True,'N_only_recoveries':len(cases),'output':str(args.output.resolve())}))

if __name__=='__main__':main()
