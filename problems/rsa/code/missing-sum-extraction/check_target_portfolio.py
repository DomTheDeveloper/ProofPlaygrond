"""Independent scalar identities, stage-two witnesses, cache and deadline checks.

This is a small correctness suite, not a public-target factoring campaign.
"""
from math import gcd,lcm,prod
from pathlib import Path
import argparse
import hashlib
import json
import multiprocessing as mp

from target_portfolio import PortfolioIndex,factor_portfolio,lucas_v,_ring_pow

RSA=Path(__file__).resolve().parents[2]
OUTPUT=RSA/'artifacts/missing-sum-extraction/target-portfolio-validation.json'


def matrix_trace(P,k,n):
    """Independent 2x2 companion-matrix exponentiation for Lucas traces."""
    def mul(a,b):
        return tuple(tuple(sum(a[i][t]*b[t][j] for t in range(2))%n
                           for j in range(2)) for i in range(2))
    result=((1,0),(0,1))
    base=((P%n,(-1)%n),(1,0))
    while k:
        if k&1:
            result=mul(result,base)
        k//=2
        if k:
            base=mul(base,base)
    return (result[0][0]+result[1][1])%n


def run(output=OUTPUT):
    # Import the already installed ECM dependency outside the tiny timeout
    # experiment, so that experiment isolates worker cancellation/cleanup.
    import sympy.ntheory.ecm
    triples=0
    for n in range(5,80,2):
        for P in range(3,10):
            a,b=2,P
            for k in range(80):
                x,y=_ring_pow(k,P,n)
                assert lucas_v(P,k,n)==a%n==(2*x+P*y)%n
                a,b=b,P*b-a
                triples+=1
    stage2_controls=[]
    for n,kwargs,expected_phase in [
        (107*1000003,dict(B1=32,B2=100,bases=(2,),lucas_parameters=(),ecm_curves=0),'stage2'),
        (107*167,dict(B1=32,B2=100,bases=(2,),lucas_parameters=(),ecm_curves=0),'stage2_replay'),
        (103*1000003,dict(B1=8,B2=30,bases=(),lucas_parameters=(3,),ecm_curves=0),'stage2'),
        (103*227,dict(B1=8,B2=30,bases=(),lucas_parameters=(3,),ecm_curves=0),'stage2_replay'),
    ]:
        result=factor_portfolio(n,seconds=2.0,**kwargs)
        assert result['pair'] and prod(result['pair'])==n,result
        assert result['attempts'][-1]['phase']==expected_phase,result
        assert result['attempts'][-1]['stage1_gcd']=='1',result
        stage2_controls.append(dict(N=str(n),expected_phase=expected_phase,result=result))
    # For a prime input, compare the complete final stage2 state with direct
    # a^(lcm(1..B1)*last_prime), or an independent companion-matrix trace.
    direct_state_checks=0
    n=1000003
    for B1,B2 in [(8,30),(32,100),(100,500)]:
        E=lcm(*range(1,B1+1))
        result=factor_portfolio(n,seconds=3.0,B1=B1,B2=B2,
                                bases=(2,3),lucas_parameters=(3,4),ecm_curves=0)
        assert result['pair'] is None
        for attempt in result['attempts']:
            if attempt['status']!='completed_no_factor':
                continue
            last=attempt['last_stage2_prime']
            parameter=attempt['parameter']
            if attempt['method']=='pollard_p_minus_1':
                assert int(attempt['stage1_residue'])==pow(parameter,E,n)
                assert int(attempt['last_stage2_state'])==pow(parameter,E*last,n)
            else:
                T=int(attempt['stage1_residue'])
                assert T==matrix_trace(parameter,E,n)
                x,y=map(int,attempt['last_stage2_state'])
                assert (2*x+T*y)%n==matrix_trace(parameter,E*last,n)
            direct_state_checks+=1
    shared=PortfolioIndex(100,1000)
    n=(2**127-1)*(2**61-1)
    timeout=factor_portfolio(n,seconds=.01,shared=shared,bases=(),lucas_parameters=(),
                             ecm_B1=100000,ecm_B2=1000000,ecm_curves=1)
    assert timeout['status']=='unknown' and timeout['index_reused'] and timeout['build_ns']==0
    assert timeout['attempts'] and timeout['attempts'][-1]['status']=='deadline',timeout
    assert not mp.active_children()
    first=factor_portfolio(n,seconds=.01,B1=257,B2=257,bases=(),lucas_parameters=(),ecm_curves=0)
    second=factor_portfolio(n,seconds=.01,B1=257,B2=257,bases=(),lucas_parameters=(),ecm_curves=0)
    assert first['build_ns']>0 and not first['index_reused']
    assert second['build_ns']==0 and second['index_reused']
    source=Path(__file__).with_name('target_portfolio.py')
    record=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                validation_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                lucas_and_ring_triples_checked=triples,
                independent_complete_stage2_state_checks=direct_state_checks,
                stage2_positive_controls=stage2_controls,deadline_ecm=timeout,
                cache_build_charged_ns_first=first['build_ns'],
                cache_build_charged_ns_second=second['build_ns'],
                active_children_after_timeout=len(mp.active_children()),status='passed',
                scope='Correctness/cancellation checks only; known composite controls do not provide a large-prime performance claim.')
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(dict(status='passed',triples=triples,stage2_positive_controls=len(stage2_controls),
                          direct_state_checks=direct_state_checks,timeout_elapsed_seconds=timeout['total_ns']/1e9,
                          cache_builds_ns=[first['build_ns'],second['build_ns']],active_children=len(mp.active_children())),indent=2))
    return record


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=OUTPUT)
    run(parser.parse_args().output)
