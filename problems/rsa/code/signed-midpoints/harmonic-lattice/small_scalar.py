"""Evaluate a real harmonic directly from one full character period for small products."""
import mpmath as mp
from math import gcd,isqrt
from experiment import read,save


def blind(n):
    k=(n.bit_length()+1)//2; U=(1<<k)-1
    t=(isqrt(n-1)+1+U)//2
    excluded=[a for a in range(1,n+1) if gcd(a,n)>1]
    with mp.workdps(40):
        m=int(mp.floor(mp.log(n,2)/2)); s=4*mp.pi*mp.j*m/mp.log(n)
        nonunit_sum=mp.fsum(mp.zeta(s,mp.mpf(a)/n) for a in excluded)
        raw=1-n**(-s)*nonunit_sum/mp.zeta(s)
        sample=int(mp.nint(128*raw.real))
        threshold=2-2*mp.cospi(2*m*mp.log(mp.mpf(t)**2/n)/mp.log(n))
        diff=mp.mpf(sample)/128-threshold
        direct='undecided'
        if t*t < 2*n and abs(diff)>mp.mpf(1)/256+mp.mpf('1e-28'):
            direct='right' if diff>0 else 'left'
        return {'n':n,'m':m,'t':t,'value_times_128':sample,'threshold':float(threshold),'direction':direct,'nonunits':len(excluded),'imaginary_residual':float(abs(raw.imag))}


if __name__=='__main__':
    from scalar_phase import answer_based_source
    out=[]
    for entry in read('small-direct'):
        n=entry['n']; row=blind(n); p,q=entry['p'],entry['q']; assert answer_based_source(p,q,120)(row['m'],128)==row['value_times_128']
        assert row['direction']=='undecided' or ((p>row['t'])==(row['direction']=='right') and p!=row['t'])
        out.append(row)
    save('small-scalar',out);print(out[-1])
