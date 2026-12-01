"""Independent narrow review of N-only HH cover solver and source windows."""
from collections import Counter
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
from time import perf_counter
from types import SimpleNamespace
import hashlib
import json
import argparse
import platform
import resource
import sys

PRODUCTION=Path(__file__).resolve().parent
COVERAGE=PRODUCTION
sys.path.insert(0,str(COVERAGE));sys.path.insert(0,str(PRODUCTION))
import hh_coverage
import hh_cover_solver
from hh_cover_solver import run,source_window
from hh_coverage import generate_cover


def trial_factor(n):
    for d in range(2,isqrt(n)+1):
        if n%d==0:return d
    return None


def assert_result(n,result):
    f=trial_factor(n)
    if result['status']=='prime':
        assert f is None,('false prime',n,result)
        if result['via']=='complete_cover_exhausted':
            assert result['complete_cover_generated']
            assert result['collision']['guard']['status']=='certified'
    elif result['status']=='factor':
        a,b=result['factor_pair']
        assert f is not None and 1<a<=b<n and a*b==n,(n,result)
    else:
        assert result['status'] in ('order_search_incomplete','resource_limit','parameter_not_coprime'),(n,result)
        assert result['factor_pair'] is None


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--output");args=parser.parse_args()
    total_start=perf_counter();phases={};statuses=Counter();vias=Counter();unresolved=[]
    phase=perf_counter();oracle_cases=[]
    for n in range(2,501):
        result,ledger=run(n,{'primes':()})
        assert_result(n,result)
        statuses[result['status']]+=1;vias[result['via']]+=1
        if result['status'] not in ('prime','factor'):unresolved.append(n)
        oracle_cases.append({'N':n,'status':result['status'],'via':result['via'],'factor_pair':result['factor_pair']})
    phases['N_2_through_500_seconds']=perf_counter()-phase
    # Independent inclusion check for all small divisors in their PUBLIC cover cells.
    phase=perf_counter();coverage_rows=0;factor_witnesses=0;signed_generated=Counter()
    for n in range(3,501,2):
        if isqrt(n)**2==n:continue
        cover=generate_cover(n,m=1,skip_empty=False)
        byp={p:[] for p in range(2,isqrt(n-1)+1) if n%p==0}
        for row in cover.rows:
            coverage_rows+=1
            bounds=source_window(row,cover.window)
            assert cover.window[0]<=bounds[0]<=bounds[1]<=cover.window[1]
            signed_generated[(int(row.a>0)-int(row.a<0),int(row.b>0)-int(row.b<0))]+=1
            if row.empty_cell:
                assert bounds==(cover.window[0],cover.window[0]);continue
            for p in byp:
                if row.first_p<=p<=row.last_p and p%row.m==row.sigma%row.m:
                    u=row.a*(n//p)+row.b*p
                    assert (u-row.tau)%row.step==0
                    i=(u-row.tau)//row.step
                    assert cover.window[0]<=i<cover.window[1],('cover missed',n,p,row,i)
                    assert bounds[0]<=i<bounds[1],('narrowing missed',n,p,row,i,bounds)
                    byp[p].append(i);factor_witnesses+=1
        assert all(len(v)==1 for v in byp.values()),(n,byp)
    phases['generated_window_witness_checks_seconds']=perf_counter()-phase
    # Generic signed coefficients, exact and irrational extrema, clipping and empty cells.
    phase=perf_counter();synthetic_rows=0;integer_values=0
    for n in (12,15,16,20,49,77):
        for a,b in ((-3,-2),(-3,0),(-3,2),(0,-2),(0,2),(3,-2),(3,0),(3,2),(1,1),(-1,-1)):
            for first,last in ((1,1),(1,2),(2,5),(2,9),(3,7),(5,11),(10,12)):
                for step in (1,4,9):
                    for tau in (-7,0,5):
                        for common in ((-1000,1001),(-5,6)):
                            row=SimpleNamespace(N=n,a=a,b=b,first_p=first,last_p=last,step=step,tau=tau,empty_cell=False)
                            bounds=source_window(row,common)
                            assert common[0]<=bounds[0]<=bounds[1]<=common[1]
                            for p in range(first,last+1):
                                u=Fraction(a*n,p)+b*p
                                if u.denominator==1 and (int(u)-tau)%step==0:
                                    i=(int(u)-tau)//step
                                    if common[0]<=i<common[1]:
                                        assert bounds[0]<=i<bounds[1],(n,a,b,first,last,step,tau,common,p,u,bounds)
                                        integer_values+=1
                            synthetic_rows+=1
    row=SimpleNamespace(N=15,a=-1,b=-1,first_p=0,last_p=0,step=1,tau=0,empty_cell=True)
    assert source_window(row,(-4,7))==(-4,-4)
    phases['signed_extrema_and_rounding_seconds']=perf_counter()-phase
    # Caps intentionally fire on inputs that are not solved by elementary prechecks.
    phase=perf_counter();special=[]
    requests=[('row_cap',{'primes':(),'max_rows':0},'resource_limit'),
              ('interval_cap',{'primes':(),'max_intervals':0},'resource_limit'),
              ('baby_cap',{'primes':(),'max_babies':0},'resource_limit'),
              ('modulus_cap',{'primes':(),'max_modulus':0},'resource_limit'),
              ('index_cap',{'primes':(3,),'max_index_cells':0},'resource_limit'),
              ('empty_base_list',{'primes':(),'bases':()},'order_search_incomplete'),
              ('identity_base',{'primes':(),'bases':(1,)},'order_search_incomplete'),
              ('zero_base',{'primes':(),'bases':(0,)},'order_search_incomplete')]
    for n in (101,221):
        for label,request,expected in requests:
            result,ledger=run(n,request)
            assert_result(n,result)
            assert result['status']==expected,(n,label,result)
            assert result['status']!='prime'
            special.append({'N':n,'case':label,'status':result['status'],'complete_cover_generated':result['complete_cover_generated'],
                            'attempt_statuses':[x['status'] for x in result['base_attempts']]})
        result,_=run(n,{'primes':(),'m':n})
        assert result['status']=='parameter_not_coprime'
        special.append({'N':n,'case':'noncoprime_full_modulus','status':result['status']})
    for n in (27,45,63,75,105,125,147,165,175,189,225,243,245,315,343,375,405,441):
        result,_=run(n,{'primes':()})
        assert_result(n,result)
        assert result['status']=='factor',(n,result)
        special.append({'N':n,'case':'prime_power_or_multifactor','status':result['status'],'factor_pair':result['factor_pair']})
    phases['caps_and_status_checks_seconds']=perf_counter()-phase
    elapsed=perf_counter()-total_start
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),None)
    files=[Path(hh_cover_solver.__file__),Path(hh_coverage.__file__),PRODUCTION/'hh_collision.py',PRODUCTION/'hh_partition.py']
    report={'status':'all assertions passed','scope':'independent finite correctness review, not a factoring performance benchmark',
            'oracle_range':[2,500],'oracle_cases':len(oracle_cases),'oracle_status_counts':dict(statuses),'oracle_via_counts':{str(k):v for k,v in vias.items()},
            'unresolved_default_cases':unresolved,'source_window_checks':{'generated_rows':coverage_rows,'integer_factor_witnesses':factor_witnesses,
                'generated_sign_types':{str(k):v for k,v in signed_generated.items()},'synthetic_signed_rows':synthetic_rows,
                'eligible_integer_values':integer_values,'empty_cell_checked':True},
            'special_status_cases':special,'phase_seconds':phases,'elapsed_seconds':elapsed,
            'hardware':{'cpu':cpu,'python':sys.version,'platform':platform.platform(),'single_process':True},
            'reviewed_files':[{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in files],
            'cost_record':{'T_build':0,'T_setup':0,'T_online':0,'T_verify_seconds':elapsed,'S_index_bytes':0,
                           'S_peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                           'note':'all solver invocations and temporary independent checks charged to this review; no reusable index retained'},
            'oracle_results':oracle_cases}
    if args.output:
        Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps({k:v for k,v in report.items() if k not in ('oracle_results','special_status_cases')},indent=2))
    else:
        print(json.dumps(report,indent=2))
if __name__=='__main__':main()
