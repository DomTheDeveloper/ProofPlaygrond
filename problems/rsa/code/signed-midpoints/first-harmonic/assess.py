"""Post-score the frozen product-only readings, using separate factors solely here."""
import json
from collections import Counter
from math import isqrt
from pathlib import Path
from statistics import median
import mpmath as mp
from bounds import SCALE,EPS,certificate,feasible,score

ROOT=Path(__file__).parent/'data'

def read(name):return json.loads((ROOT/(name+'.json')).read_text())
def save(name,obj): (ROOT/(name+'.json')).write_text(json.dumps(obj,indent=2)+'\n')


def ground_truth(n,p,q):
    k=(n.bit_length()+1)//2;m=k-1
    return 4*mp.sin(mp.pi*m*mp.log(mp.mpf(p)/q)/mp.log(n))**2


def score_full(cohort):
    products=read(cohort+'-products');reports=read(cohort+'-public');keyfile=read(cohort+'-answers')
    metrics=Counter();uncertified_directions=Counter();unique=set();certified_cases={}; errors=[];cov=[];pmax=[];real_errors=[]
    for key,raw in products.items():
        n=int(raw);p,q=map(int,keyfile[key]); assert p*q==n and p>q and n.bit_length()==2048 and len({p,q}-unique)==2;unique.update((p,q))
        c=reports[key];lo_ticks=int(c['low_ticks']);hi_ticks=int(c['high_ticks']);l,u=feasible(n)
        truth=ground_truth(n,p,q);assert lo_ticks <= truth*SCALE <= hi_ticks
        mid=(mp.mpf(lo_ticks)+hi_ticks)/(2*SCALE); eps=mp.mpf(1)/256
        error=abs(truth-mid);errors.append(float(error))
        if c['within_tolerance']:
            assert error<=eps
            certified_cases[key]={'estimate':float(mid),'lower':lo_ticks/SCALE,'upper':hi_ticks/SCALE,'truth':float(truth),'error':float(error),'direction':c['direction']}
        if error<=eps:metrics['range_midpoint_in_tolerance']+=1
        if abs(truth-min(eps,mid))<=eps:metrics['zero_end_estimate_in_tolerance']+=1
        theta=2*mp.pi*1023*mp.log(mp.mpf(u)**2/n)/mp.log(n)
        mean=2-2*mp.sin(theta)/theta
        if abs(truth-mean)<=eps:metrics['model_mean_in_tolerance']+=1
        cov.append(float(min(1,mp.acos(1-eps)/theta)))
        t=(l+u)//2
        side='right' if p>t else 'left' if p<t else 'equal';uncertified_directions[side]+=1
        pmax.append(float(mp.log(mp.mpf(t)**2/n)/mp.log(mp.mpf(u)**2/n)))
        x=mp.log(mp.mpf(p)/q)/mp.log(n)
        F=(1-mp.exp(-4*mp.log(p)/mp.log(n)))*(1-mp.exp(-4*mp.log(q)/mp.log(n)))
        delta=(1-mp.exp(-2))**2-F
        assert abs(delta-4*mp.exp(-2)*mp.sinh(x)**2)<mp.mpf('1e-50')
        rounded=mp.nint(F*2**34)/2**34
        recon=4*mp.sin(mp.pi*1023*mp.asinh(mp.e/2*mp.sqrt(max(0,(1-mp.exp(-2))**2-rounded))))**2
        e=abs(truth-recon);real_errors.append(float(e)); assert e < eps
    return {'products':len(products),'certified':len(certified_cases),'certified_cases':certified_cases,
            'actual_directions':dict(uncertified_directions),'other_predictions':dict(metrics),
            'range_midpoint_median_error':median(errors),'range_midpoint_largest_error':max(errors),
            'mean_model_probability_of_zero_end_success':sum(cov)/len(cov),'mean_model_left_probability':sum(pmax)/len(pmax),
            'largest_error_real_quotient_calibration':max(real_errors)}


def score_blocks(tag):
    public=read(tag+'-products');answers=read(tag+'-answers');rows=read(tag+'-blocks');stats=[]
    for key,row in rows.items():
        n=int(public[key]);p,q=map(int,answers[key]);assert p*q==n
        if not row.get('completed'):continue
        l,h=int(row['row_low']),int(row['row_high']); assert l<=p<=h and row['within_tolerance']
        a,b=feasible(n);t=(a+b)//2;assert row['direction']=='undecided' or (p>t)==(row['direction']=='right')
        val=ground_truth(n,p,q);lt,ht=map(int,[row['low_ticks'],row['high_ticks']]); assert lt<=val*SCALE<=ht
        error=abs(val-(mp.mpf(lt)+ht)/(2*SCALE)); assert error<=mp.mpf(1)/256
        exact=score(n,p);assert exact[0]<=val*SCALE<=exact[1]
        stats.append({'case':key,'absolute_error':float(error),'interval_positions':h-l+1,'estimate':(lt+ht)/(2*SCALE),'actual':float(val),'direction':row['direction'],'jacobi_tests':row['jacobi_tests'],'seconds':row['wall_seconds']})
    return {'products':len(public),'completed':len(stats),'details':stats}


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('mode',choices=['full','medium']);args=parser.parse_args()
    mp.mp.dps=72
    if args.mode=='full':
        result={s:score_full(s) for s in ['archived','fresh','control','holdout']};save('full-audit',result)
        print(json.dumps(result['holdout'],indent=2))
    else:
        result={str(b):score_blocks('bits'+str(b)) for b in [24,32,40,48,56,64,72,80,88,96]};save('block-audit',result)
        print([(b,d['products'],d['completed']) for b,d in result.items()])
