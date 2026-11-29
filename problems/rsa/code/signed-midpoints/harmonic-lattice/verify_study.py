"""Replay every public certificate and transcript. --spectra also recalculates raw complex values."""
import argparse
from collections import Counter
import json
from fractions import Fraction
from math import isqrt
from statistics import median
import mpmath as mp
from experiment import read, save
from geometry import Decoder
from trials import review
from one_reading import score
from windows import check as review_three
from lattice import verify as verify_three


def audit(recalculate=False):
    products=read('window-cohort'); controls=read('control-answers')
    blind=read('blind-window-certificates'); review(products,blind)
    assert len(products)==34 and len(controls)==4
    first=Counter(); first_rank=Counter(); gap=[]; public_margin=[]
    max_error=mp.mpf(0); num_spectra=0; all_answers={}
    for cohort in ['archived','fresh','control']:
        group=read(cohort+'-products'); truth=read(cohort+'-answers'); all_answers.update(truth)
        singles=read(cohort+'-one-reading')
        if cohort=='control':
            samples=read('control-first-readings'); info={}
        else:
            info=read(cohort+'-spectral-results'); samples=read(cohort+'-readings')
            review(group,read(cohort+'-205'),samples)
            review_three(group,read(cohort+'-windows'))
            if cohort=='fresh':
                review(group,read('fresh-195'),samples)
        for key,raw in group.items():
            n=int(raw); p,q=map(int,truth[key]); assert n==p*q and (p.bit_length(),q.bit_length(),n.bit_length())==(1024,1024,2048)
            r=isqrt(n-1)+1; U=2**1024-1; t=(r+U)//2
            assert blind[key]['upper_edge']['divisors']==[]
            assert blind[key]['midpoint']['divisors']==([str(p)] if key in controls else [])
            if key not in controls:
                # A factor outside the window gives a certified nonzero magnitude at f=1.
                assert t**8<8*n**4
                top=min(8*(t-r),U)*(2**408+1); den=U*U
                e=den.bit_length()-top.bit_length(); e+=int((top<<e)<den)
                public_margin.append(e)
            one=score(n,t,t,samples[key][0]); assert one==singles[key]['arithmetic']
            actual='right' if p>t else 'left'
            if key in controls:
                assert one['direction']=='undecided' and 2**339 < abs(p-t) < 2**408
            else:
                assert one['direction']==actual
                first[actual]+=1;gap.append(abs(one['difference_at_center']))
            if 'rank_median' in singles[key]:
                bracket=read('archived-rank-cutoffs')[key]; a,b=map(int,[bracket['lo'],bracket['hi']]); d=singles[key]['rank_median']['direction']
                assert score(n,a,b,samples[key][0])==singles[key]['rank_median']
                assert (d=='left' and p<a) or (d=='right' and p>b)
                first_rank[d]+=1
            decoder=Decoder(n)
            with mp.workprec(1240):
                log_p,log_q=mp.log(p,2),mp.log(q,2)
                for rd in samples[key]:
                    if recalculate:
                        freq=decoder.state.query()[0]
                        f=mp.mpf(freq.numerator)/freq.denominator
                        # Independent path: no fixed-point phase code is used to build this value.
                        a=mp.expjpi(-2*f*log_p); b=mp.expjpi(-2*f*log_q)
                        exact=(1-a)*(1-b)
                        rounded=[int(mp.nint(64*exact.real)),int(mp.nint(64*exact.imag))]
                        assert rounded==rd
                        err=abs((rd[0]+mp.j*rd[1])/64-exact)
                        assert err<mp.mpf(1)/64
                        max_error=max(max_error,err); num_spectra+=1
                    decoder.consume(rd)
                    if key not in controls and decoder.state.step==3*229:
                        local=info[key]['lattice_after_229']; center=decoder.center_row()
                        assert center==int(local['center'])
                        assert verify_three(n,center,1<<339,list(map(int,local['polynomial'])))==[p]
                if key not in controls:
                    assert len(samples[key])==341 and decoder.finish()==(p,q)
                    assert info[key]['lattice_after_229']
    records=read('archived-primality')+read('new-primality')
    values=set(v for pair in all_answers.values() for v in pair)
    assert len(values)==68 and values=={r['n'] for r in records}
    assert all(r['primes_tested']==42602 and r['base_limit']==514089 and r['composite_witness']==0 for r in records)
    direct=read('small-direct')
    for row in direct:
        n=row['n']; decoder=Decoder(n)
        for step in row['steps']:
            assert decoder.state.query()[0]==Fraction(step['f']); decoder.consume(step['value_times_64'])
        assert decoder.finish()==(row['p'],row['q']) and row['nonunits']==row['p']+row['q']-1
    out={'products':len(products),'independent':sum(first.values()),'conditioned':len(controls),
         'blind_factors':len(controls),'blind_upper_row_decisions':len(products),'direct_small':len(direct),
         'independent_first_comparison':dict(first),'archived_rank_first':dict(first_rank),
         'raw_absolute_midpoint_gap_min_median_max':[min(gap),median(gap),max(gap)],
         'product_only_cosine_gap_exponent_min_max':[min(public_margin),max(public_margin)],
         'verified_prime_candidates':len(values)}
    if recalculate:
        out.update({'complex_readings_recalculated':num_spectra,'max_complex_rounding_error':float(max_error)})
        save('audit-summary',out)
    print(json.dumps(out,indent=2))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--spectra',action='store_true');audit(parser.parse_args().spectra)
