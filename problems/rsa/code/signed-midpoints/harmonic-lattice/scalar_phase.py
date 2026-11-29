"""Only one nonnegative rounded number per observation, at a public harmonic of 1/log(N)."""
import json
import math
from fractions import Fraction
import mpmath as mp
from geometry import Decoder, unit_phase
from higher_lattice import certificate, verify
from experiment import read,save


class ScalarDecoder(Decoder):
    def harmonic(self):
        f=self.state.query()[0]
        # Round downward to keep the first harmonic monotone for every balanced product.
        num=f.numerator*self.log_n; den=f.denominator << (self.prec+1)
        return num//den

    def consume_scalar(self, reading, denominator=64):
        if type(reading) is not int or not 0<=reading<=4*denominator:
            raise ValueError('Expected a quantized real value in [0,4]')
        _,sign,start,span=self.state.query()
        self.state=self.state.advance(sign*(1-reading/(2*denominator)),start,span)


def answer_based_source(p,q,bits):
    with mp.workprec(bits+96):
        alpha=mp.log(mp.mpf(p)/q)/mp.log(p*q)
        fixed=int(mp.nint(mp.ldexp(alpha,bits)))
    def read_at(m,denominator=64):
        value=2-2*unit_phase(fixed,Fraction(m),bits,2).real
        return round(denominator*value)
    return read_at


def first_decision(n,t,reading,denominator=64):
    # For 2048-bit products of two 1024-bit primes, 2m/log2(N)<1.
    m=1023
    with mp.workdps(80):
        arg=2*m*mp.log(mp.mpf(t)**2/n)/mp.log(n)
        threshold=2-2*mp.cospi(arg)
        diff=mp.mpf(reading)/denominator-threshold
        error=mp.mpf(1)/(2*denominator)+mp.mpf('1e-60')
        direction='right' if diff>error else ('left' if diff < -error else 'undecided')
        return direction,float(diff)


def records(cohort):
    products=read(cohort+'-products'); truth=read(cohort+'-answers'); out={};tapes={}
    for key,raw in products.items():
        n=int(raw); p,q=map(int,truth[key]); dec=ScalarDecoder(n)
        source=answer_based_source(p,q,dec.prec+32)
        assert dec.harmonic()==1023
        t=(math.isqrt(n-1)+1+(1<<1024)-1)//2
        by_precision={}
        for den in [4,8,16,32,64,128,256]:
            s=source(1023,den); direction,diff=first_decision(n,t,s,den)
            assert direction=='undecided' or (direction=='right')==(p>t)
            by_precision[str(den)]={'value':s,'direction':direction,'gap':diff}
        row={'first':by_precision}; rds=[]
        rounds=1 if cohort=='control' else 341
        for j in range(rounds):
            m=dec.harmonic(); r=source(m); rds.append(r); dec.consume_scalar(r)
            if j+1==205 or (j+1==195 and cohort=='fresh'):
                degree,radius_bits=(2,408) if j+1==205 else (3,437)
                center=dec.center_row(); polys,divisors=certificate(n,center,1<<radius_bits,degree)
                assert divisors==[p]
                row[str(j+1)]={'center':str(center),'m':degree,'radius_bits':radius_bits,
                               'polynomials':[[str(c) for c in poly] for poly in polys]}
        if rounds==341:
            assert dec.finish()==(p,q)
        out[key]=row;tapes[key]=rds
    save(cohort+'-scalar-results',out)
    from experiment import ROOT
    (ROOT/(cohort+'-scalar-readings.json')).write_text(json.dumps(tapes,separators=(',',':'))+'\n')


def audit():
    precision_grid=[4,8,16,32,64,128,256]
    counts={'independent':{str(d):0 for d in precision_grid},'control':{str(d):0 for d in precision_grid}}
    checked=0; largest_error=0
    for cohort in ['archived','fresh','control']:
        results=read(cohort+'-scalar-results'); samples=read(cohort+'-scalar-readings');answers=read(cohort+'-answers')
        for key,ns in read(cohort+'-products').items():
            n=int(ns);p,q=map(int,answers[key]);dec=ScalarDecoder(n)
            with mp.workprec(1240):
                lp,lq,ln=mp.log(p),mp.log(q),mp.log(n)
                for index,r in enumerate(samples[key],1):
                    m=dec.harmonic()
                    raw=(1-mp.expjpi(-4*m*lp/ln))*(1-mp.expjpi(-4*m*lq/ln))
                    assert abs(raw.imag)<mp.mpf('1e-55') and int(mp.nint(64*raw.real))==r
                    largest_error=max(largest_error,float(abs(raw.real-mp.mpf(r)/64)));checked+=1
                    if index==1:
                        t=(math.isqrt(n-1)+1+(1<<1024)-1)//2
                        for d in precision_grid:
                            item=results[key]['first'][str(d)]
                            assert int(mp.nint(d*raw.real))==item['value']
                            direction,gap=first_decision(n,t,item['value'],d); assert direction==item['direction'] and gap==item['gap']
                            if direction!='undecided':
                                assert (direction=='right')==(p>t)
                                counts['control' if cohort=='control' else 'independent'][str(d)]+=1
                    dec.consume_scalar(r)
                    if str(index) in results[key]:
                        item=results[key][str(index)];t=dec.center_row();assert t==int(item['center'])
                        polys=[list(map(int,c)) for c in item['polynomials']]
                        assert verify(n,t,1<<item['radius_bits'],item['m'],polys)==[p]
            if cohort!='control':
                assert dec.finish()==(p,q)
    result={'scalar_measurements_checked':checked,'largest_rounding_error':largest_error,'first_cut_certified_by_denominator':counts}
    save('scalar-audit',result);print(json.dumps(result,indent=2))


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cohort',choices=['archived','fresh','control','audit']);cli=parser.parse_args()
    if cli.cohort=='audit':
        audit()
    else:
        records(cli.cohort)
