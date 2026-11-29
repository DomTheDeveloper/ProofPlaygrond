"""First-cut comparisons with a single real magnitude at one fixed height."""
import mpmath as mp
from math import isqrt
from experiment import read,save


def threshold(n,t):
    return 2*(mp.cospi(mp.log(mp.mpf(t)**2/n,2))-mp.cospi(mp.log(n,2)))


def rounded_magnitude(p,q):
    a=mp.expjpi(-2*mp.log(p,2)); b=mp.expjpi(-2*mp.log(q,2))
    return int(mp.nint(64*abs((1-a)*(1-b))))


def classify(n,lo,hi,sample):
    with mp.workdps(80):
        observed=mp.mpf(sample)/64
        lower_limit=threshold(n,hi); upper_limit=threshold(n,lo)
        err=mp.mpf(1)/128+mp.mpf('1e-60')
        decision='undecided'
        if observed+err<lower_limit:
            decision='right'
        if observed-err>upper_limit:
            decision='left'
        return {'magnitude_times_64':sample,'min_threshold':float(lower_limit),
                'max_threshold':float(upper_limit),'direction':decision,
                'measured_gap':float(observed-(lower_limit+upper_limit)/2)}


def main():
    medians=read('archived-rank-cutoffs');result={}
    with mp.workdps(80):
        for cohort in ['archived','fresh','control']:
            prods=read(cohort+'-products');answers=read(cohort+'-answers')
            for key,ns in prods.items():
                n=int(ns);p,q=map(int,answers[key]); s=rounded_magnitude(p,q)
                t=(isqrt(n-1)+1+(1<<1024)-1)//2
                result[key]={'arithmetic':classify(n,t,t,s)}
                if key in medians:
                    bounds=medians[key]; result[key]['rank_median']=classify(n,int(bounds['lo']),int(bounds['hi']),s)
            rows=[result[key]['arithmetic'] for key in prods];print(cohort,[(side,sum(v['direction']==side for v in rows)) for side in ['left','right','undecided']],min(abs(v['measured_gap']) for v in rows))
    save('single-magnitude',result)


if __name__=='__main__':
    main()
