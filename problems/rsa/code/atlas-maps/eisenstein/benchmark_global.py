"""Check every sign decision of the global search by independent exact arithmetic."""
import csv
import json
from dataclasses import asdict
from math import factorial, gcd, isqrt
from pathlib import Path
from time import perf_counter

from benchmark_local import suite
from eisenstein_blocks import point_scan
from global_cover import search_global
from native import native_lll

OUT = Path(__file__).parent


def small_by_horner(q, n, m, b):
    # Independent of the root isolator and of the autocorrelation used in the search.
    # Numerator A+B*z+(C+D*z)*s, where z²=4N-3b² and s²=-3.
    d = 4*n-3*b*b
    a0 = a1 = c0 = c1 = 0
    den = 1
    for u, v in reversed(q):
        a0, a1, c0, c1 = (a1*d+3*b*c0, a0+3*b*c1, c1*d-b*a0, c0-b*a1)
        a0 += den*(2*u-v)
        c0 += den*v
        den *= 2
    real = a0*a0+a1*a1*d+3*(c0*c0+c1*c1*d)-n**m*den*den
    irr = 2*a0*a1+6*c0*c1
    if real == 0:
        return irr < 0
    if irr == 0 or (real < 0) == (irr < 0):
        return real < 0
    # Compare absolute values without using floating point.
    return (real*real > irr*irr*d) if real < 0 else (real*real < irr*irr*d)


def main():
    rows = []
    example = None
    cases = [(p,q,g) for p,q,g in suite() if g in ('small-exhaustive','8-bit primes','10-bit primes')]
    with native_lll() as reduce_rows:
        for p, q, group in cases:
            n = p*q
            last = isqrt(n//3)
            truth = point_scan(n, 1, last)
            for m in (1, 2):
                start = perf_counter()
                log = []
                found, stats = search_global(n, m, reduce_rows=reduce_rows, log=log)
                seconds = perf_counter()-start
                assert found == truth, (n, m, found, truth)
                assert len(found) == 2*(p%3==1)
                if found:
                    (a,b),(c,d) = found
                    assert gcd(a*d-b*c,n) in (p,q)
                checked = 0
                for e in log:
                    local = {b for l,r in e['ranges'] for b in range(l,r+1)}
                    independent = {b for b in range(1,last+1) if small_by_horner(e['q'],n,m,b)}
                    assert local == independent, (n, e, local ^ independent)
                    support = [i for i,c in enumerate(e['q']) if tuple(c)!=(0,0)]
                    degree = support[-1]-support[0]
                    spacing = (len(local)-1)//degree
                    if spacing>0:
                        assert (3**(2*degree)*spacing**(4*degree)*factorial(degree)**4
                                <= 4**(4*degree)*n**degree)
                    checked += last
                    lo,hi = e['seed_block']
                    gap = any(l > hi+1 for l,r in e['ranges'])
                    if len(e['ranges']) > 1 and gap and (example is None or n < example['N']):
                        example = dict(N=n, p=p, other_prime=q, representations=found,
                                       sector=[1,last], **e)
                rows.append(dict(N=n,p=p,q=q,group=group,m=m,points=len(found),seconds=seconds,
                                 horner_signs_checked=checked, **asdict(stats)))
    with (OUT/'global_trials.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=rows[0]); w.writeheader(); w.writerows(rows)
    by_m = {}
    for m in (1,2):
        b = [r for r in rows if r['m']==m]
        keys = ('calls','certificates','remote_disconnected_certificates','coordinates_covered',
                'outside_initial_block','singleton_scans','horner_signs_checked','seconds')
        by_m[m] = dict(cases=len(b), **{key:sum(r[key] for r in b) for key in keys})
    print(json.dumps(by_m), flush=True)
    print(json.dumps(example), flush=True)
    (OUT/'global_summary.json').write_text(json.dumps(by_m,indent=2)+'\n')
    if example:
        (OUT/'disconnected_example.json').write_text(json.dumps(example,indent=2)+'\n')


if __name__ == '__main__':
    main()
