"""Compare genuinely product-only calculations with synthetic spectral measurements."""
import json
from math import isqrt
from pathlib import Path
from fractions import Fraction
from geometry import Decoder, fixed_log2, unit_phase
from lattice import certificate
from readings import SyntheticReadings, PeriodReadings

ROOT=Path(__file__).parent / 'data'


def read(name):
    return json.loads((ROOT/(name+'.json')).read_text())


def save(name,data):
    (ROOT/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')


def cutoff_band(n, lo, hi, prec):
    log_n=fixed_log2(n,prec)
    # Allow multiple units for each scaled log rounding, including the public log N.
    return (Fraction(2*fixed_log2(lo,prec)-log_n-5,1<<prec),
            Fraction(2*fixed_log2(hi,prec)-log_n+5,1<<prec))


def forced_zeros(n, k):
    upper=(1<<k)-1
    m=1
    while pow(upper, 2*(1 << m)) < 2*pow(n,1 << m):
        m+=1
    return m-1


def gray_audit(p, q, k):
    precision=k+140
    z_fixed=fixed_log2(p,precision)-fixed_log2(q,precision)
    binary_prev=0
    near=0
    smallest=1
    for j in range(k-2):
        binary=(z_fixed >> (precision-j-1)) & 1
        half_turns=Fraction(1<<j)
        score=unit_phase(z_fixed,half_turns,precision).real
        assert (score < 0) == (binary != binary_prev)
        near+=int(abs(score)<=1/128)
        smallest=min(smallest,abs(score))
        binary_prev=binary
    return near,smallest


def analyze(key, n, factors, rank_cutoff):
    decoder=Decoder(n)
    k=decoder.bits
    p,q=factors
    assert p>q and p*q==n and p.bit_length()==q.bit_length()==k
    source=SyntheticReadings(p,q,decoder.prec)
    readings=[]
    upper=(1<<k)-1
    mid=(isqrt(n-1)+1+upper)//2
    cuts={'arithmetic':cutoff_band(n,mid,mid,decoder.prec)}
    if rank_cutoff:
        cuts['rank_median']=cutoff_band(n,int(rank_cutoff['lo']),int(rank_cutoff['hi']),decoder.prec)
    cut_data={}
    true_z=Fraction(fixed_log2(p,decoder.prec)-fixed_log2(q,decoder.prec),1<<decoder.prec)
    lattice_result=None
    for j in range((k-2+2)//3):
        f=decoder.state.query()[0]
        reading=source.read(f)
        readings.append(reading)
        decoder.consume(reading)
        a,b=decoder.state.band()
        assert a<true_z<b
        for name,(lo,hi) in cuts.items():
            if name not in cut_data and (b<lo or a>hi):
                side='left' if b<lo else 'right'
                threshold=(mid,mid) if name=='arithmetic' else (int(rank_cutoff['lo']),int(rank_cutoff['hi']))
                assert (side=='left' and p<threshold[0]) or (side=='right' and p>threshold[1])
                cut_data[name]=[j+1,side]
        if j+1==229:
            # dp/dz < (ln 2/2) * 2^1024 near every admissible row, so a midpoint
            # from 229 readings is within 2^339 of p, with generous slack.
            t=decoder.center_row()
            coeffs, roots=certificate(n,t,1<<339)
            assert roots == [p]
            lattice_result={'center':str(t),'polynomial':[str(c) for c in coeffs]}
    assert decoder.finish()==(p,q)
    near,small=gray_audit(p,q,k)
    return readings, {'cutoffs':cut_data,'dyadic_ambiguous':near,'min_abs_dyadic':small,
                      'public_initial_zero_bits':forced_zeros(n,k),'lattice_after_229':lattice_result}


def large():
    rank=read('archived-rank-cutoffs')
    for cohort in ['archived','fresh']:
        products=read(cohort+'-products')
        answers=read(cohort+'-answers')
        all_samples, results={},{}
        for key,decimal in products.items():
            samples,row=analyze(key,int(decimal),tuple(map(int,answers[key])),rank.get(key))
            all_samples[key]=samples
            results[key]=row
        (ROOT/(cohort+'-readings.json')).write_text(json.dumps(all_samples,separators=(',',':'))+'\n')
        save(cohort+'-spectral-results',results)


def tiny():
    # The direct calculation sees only the integer N; the Euler product is checked afterward.
    cases=[713,899,1517,1927,2491,3599,12317,29747]
    results=[]
    for n in cases:
        decoder=Decoder(n)
        blind=PeriodReadings(n)
        path=[]
        for j in range(decoder.bits//3):
            f=decoder.state.query()[0]
            response=blind.read(f)
            path.append({'f':str(f),'value_times_64':response})
            decoder.consume(response)
        p,q=decoder.finish()
        for row in path:
            assert SyntheticReadings(p,q,decoder.prec).read(Fraction(row['f']))==row['value_times_64']
        results.append({'n':n,'p':p,'q':q,'gcd_checks':n,'nonunits':len(blind.nonunits),'steps':path})
    save('small-direct',results)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['large','small'])
    mode=parser.parse_args().mode
    (large if mode=='large' else tiny)()
