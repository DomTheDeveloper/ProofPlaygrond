"""Small independent scalar/certificate checks; not a performance benchmark.

This preserves the independently executed review checks in a reusable program.
"""
from pathlib import Path
from math import isqrt
import argparse
import hashlib
import json
import random
import sys


def filter_checks():
    from power_fiber_search import HalfSumIndex
    from power_congruences import dyadic_half_sum
    from progression_fibers import ProgressionIndex
    rng = random.Random(6422671)
    report = dict(filter_blocks=0, filter_scalar_positions=0,
                  huge_integer_pair_survivals=0, progression_windows=0)
    for p in (3,5,7,11,13,17,19,23,97):
        m = p*p
        qr = {x*x%m for x in range(m)}
        for width in (1,2,17,65):
            idx = HalfSumIndex((p,), width=width, dyadic=False)
            for n in {0,p,m-p,1,m-1,*[rng.randrange(m) for _ in range(5)]}:
                prepared = idx.prepare(n)
                for start in (-m-7,m-1,2**2047+12345):
                    mask = idx.block(prepared,start,width)
                    expected = sum(1<<j for j in range(width)
                                   if ((start+j)**2-n)%m in qr)
                    assert mask == expected, (p,width,n,start)
                    report['filter_blocks'] += 1
                    report['filter_scalar_positions'] += width
    idx = HalfSumIndex((3,5,7,11,97),width=17)
    for _ in range(1000):
        x = rng.getrandbits(1024)|1
        y = rng.getrandbits(1024)|1
        n,a = x*y,(x+y)//2
        assert dyadic_half_sum(n,a)
        assert idx.block(idx.prepare(n),a-9,17)&(1<<9)
        report['huge_integer_pair_survivals'] += 1
    for ps in [(),(3,),(3,5),(3,5,7,11,13)]:
        qrs = [(p*p,{x*x%(p*p) for x in range(p*p)}) for p in ps]
        for width in (1,17):
            for lanes in (1,3,256):
                index = ProgressionIndex(ps,width=width,max_lanes=lanes,short_blocks=0)
                for n in [15,77,143,(1<<2047)+97]:
                    for lo in [0,100,(1<<1023)+123]:
                        hi = lo+67
                        ranked,meta = index.setup(n,(0,1,lo,hi),None)
                        expected = [a for a in range(lo,hi+1) if dyadic_half_sum(n,a)
                                    and all((a*a-n)%m in qr for m,qr in qrs)]
                        assert list(ranked.candidates(lo,hi,False)) == expected, (ps,width,lanes,n,lo,meta)
                        report['progression_windows'] += 1
    report['status'] = 'passed'
    return report


def extraction_checks(source):
    from sum_extraction import StreamingIndex,extract_sum,crt_extract
    rng = random.Random(1674211)
    report = dict(odd_budget_queries=0,crt_cases=0,crt_budget_cases=0,large_endpoint_crt=0)
    for ps,width,lanes in [((),1,1),((),3,2),((3,),1,1),((5,),7,3),
                           ((3,5,7),3,9),((3,5,7,11),9,256)]:
        idx = StreamingIndex(ps,width=width,max_lanes=lanes)
        for _ in range(180):
            n = rng.randrange(5,2500)|1
            lo = rng.randrange(-100,n+4)
            hi = lo+rng.randrange(0,200)
            splits = [(d,n//d) for d in range(2,isqrt(n)+1)
                      if n%d==0 and lo<=d+n//d<=hi]
            for warmup in (0,1,2):
                for blocks,squares in ((0,0),(1,0),(1,1),(2,2),(7,None),(None,None)):
                    out = extract_sum(n,lo,hi,shared=idx,max_blocks=blocks,
                                      max_squares=squares,warmup_blocks=warmup)
                    if out['pair']:
                        assert tuple(out['pair']) in splits, (n,lo,hi,out,splits)
                    else:
                        assert not any(sum(pq)<=int(out['covered_sum_through']) for pq in splits), (n,lo,hi,out,splits)
                        if out['status']=='exhausted':
                            assert not splits, (n,lo,hi,out,splits)
                    assert lo-1<=int(out['covered_sum_through'])<=hi, (n,lo,hi,out)
                    if blocks is not None:
                        assert out['blocks']<=blocks
                    if squares is not None:
                        assert out['square_tests']<=squares
                    report['odd_budget_queries'] += 1
    for ps in [(),(3,),(5,),(3,5),(3,5,7)]:
        for _ in range(80):
            n = rng.randrange(5,2000)|1
            lo = rng.randrange(-150,1000)
            hi = lo+rng.randrange(0,1200)
            qr = {p:{i*i%p for i in range(p)} for p in ps if n%p}
            expected = [s for s in range(lo,hi+1) if s%4==(n+1)%4
                        and all((s*s-4*n)%p in vals for p,vals in qr.items())]
            pairs = [(d,n//d) for d in range(2,isqrt(n)+1)
                     if n%d==0 and lo<=d+n//d<=hi]
            for mode in ['join','scan']:
                out = crt_extract(n,lo,hi,primes=ps,max_outputs=None,
                                  stop_on_factor=False,mode=mode)
                assert out['outputs']==len(expected), (ps,n,lo,hi,len(expected),out)
                assert bool(out['pair'])==bool(pairs), (ps,n,lo,hi,pairs,out)
                for budget in [0,1,2,len(expected)]:
                    limited = crt_extract(n,lo,hi,primes=ps,max_outputs=budget,
                                          stop_on_factor=False,mode=mode)
                    assert limited['outputs']==min(budget,len(expected)), (ps,n,lo,hi,budget,expected,limited)
                    assert (limited['status']=='unknown')==(budget<len(expected)), (ps,n,lo,hi,budget,expected,limited)
                    report['crt_budget_cases'] += 1
                report['crt_cases'] += 1
        for lo in [10**700+17,-10**700-31]:
            hi,n = lo+300,(1<<2047)+97
            a = crt_extract(n,lo,hi,primes=ps,max_outputs=None,stop_on_factor=False,mode='join')
            b = crt_extract(n,lo,hi,primes=ps,max_outputs=None,stop_on_factor=False,mode='scan')
            assert a['outputs']==b['outputs'], (ps,lo,a,b)
            report['large_endpoint_crt'] += 1
    report['source_sha256'] = hashlib.sha256(source.read_bytes()).hexdigest()
    report['status'] = 'passed'
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path,
                        default=Path(__file__).resolve().parents[4])
    parser.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[2]/'artifacts/missing-sum-extraction/reviews')
    args = parser.parse_args()
    code = args.repo/'problems/rsa/code/atlas-maps'
    sys.path.insert(0,str(code))
    args.output.mkdir(parents=True,exist_ok=True)
    checks = [('independent_filter_review.json',filter_checks()),
              ('independent_extraction_review.json',extraction_checks(code/'sum_extraction.py'))]
    for name,result in checks:
        (args.output/name).write_text(json.dumps(result,indent=2)+'\n')
        print(name,json.dumps(result,sort_keys=True))


if __name__=='__main__':
    main()
