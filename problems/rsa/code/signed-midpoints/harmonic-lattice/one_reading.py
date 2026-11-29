"""Certify an interior comparison from one rounded reading whenever its error band permits."""
import json
from math import cos, isqrt, pi
from geometry import Decoder, unit_phase
from readings import SyntheticReadings
from experiment import read, save, cutoff_band


def score(n, t_lo, t_hi, reading):
    decoder=Decoder(n)
    f=decoder.state.query()[0]
    phase=unit_phase(decoder.log_n,f,decoder.prec)
    obs=phase.real-(phase*complex(*reading)/64).real/2
    lo,hi=cutoff_band(n,t_lo,t_hi,decoder.prec)
    low_threshold=cos(pi*float(hi))
    high_threshold=cos(pi*float(lo))
    error=1/125
    branch='undecided'
    if obs-error>high_threshold:
        branch='left'
    if obs+error<low_threshold:
        branch='right'
    return {'normalized_cosine':obs,'threshold_low':low_threshold,'threshold_high':high_threshold,
            'difference_at_center':obs-(low_threshold+high_threshold)/2,'error':error,'direction':branch}


def main():
    medians=read('archived-rank-cutoffs')
    for cohort in ['archived','fresh','control']:
        if cohort=='control':
            samples={}
            for key, pair in read('control-answers').items():
                p,q=map(int,pair)
                public=Decoder(p*q)
                source=SyntheticReadings(p,q,public.prec)
                samples[key]=[source.read(public.state.query()[0])]
            save('control-first-readings',samples)
        else:
            samples=read(cohort+'-readings')
        out={}
        for key,ns in read(cohort+'-products').items():
            n=int(ns); k=(n.bit_length()+1)//2
            mid=(isqrt(n-1)+1+(1<<k)-1)//2
            out[key]={'arithmetic':score(n,mid,mid,samples[key][0])}
            if key in medians:
                md=medians[key]
                out[key]['rank_median']=score(n,int(md['lo']),int(md['hi']),samples[key][0])
        save(cohort+'-one-reading',out)
        print(cohort,{name:[v[name]['direction'] for v in out.values()].count('undecided') for name in next(iter(out.values()))})


if __name__=='__main__':
    main()
