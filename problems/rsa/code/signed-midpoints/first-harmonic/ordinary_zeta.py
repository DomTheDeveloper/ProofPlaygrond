"""Evaluate a smoothed coefficient of zeta''/zeta from zeta alone, on small test inputs."""
from math import ceil, factorial, log, pi, sqrt
from pathlib import Path
import json
import numpy as np
import mpmath as mp


def zeta_pair_grid(t, step, cutoff, order=12):
    """Euler-Maclaurin on Re(s)=2. Compute both derivatives of the correction analytically."""
    s=2+1j*t; K=cutoff; logk=log(K)
    ns=np.arange(1,K,dtype=float); lns=np.log(ns); squared=lns*lns
    first=(1/(ns*ns)).astype(complex); ratio=np.exp(-1j*step*lns)
    z=np.empty(len(t),complex); z2=np.empty(len(t),complex)
    for j in range(len(t)):
        if j%512==0:
            first=np.exp(-1j*t[j]*lns)/(ns*ns)
        z[j]=first.sum();z2[j]=np.sum(first*squared);first*=ratio
    at=np.exp(-s*logk); tail=K*at/(s-1)
    z+=tail+at/2
    z2+=tail*((logk+1/(s-1))**2+1/(s-1)**2)+at*(logk*logk/2)
    scaled=np.ones_like(s);H=np.zeros_like(s);Q=np.zeros_like(s)
    for j in range(2*order-1):
        r=1/(s+j);scaled*=((s+j)/K);H+=r;Q+=r*r
        if j%2==0:
            v=j+2;term=float(mp.bernfrac(v)[0]/(mp.bernfrac(v)[1]*factorial(v)))*at*scaled
            z+=term;z2+=term*((H-logk)**2-Q)
    return z,z2


def recover(n,step=.20,scale=12):
    tau=scale*n; Tmax=8.0*tau;num=ceil(Tmax/step)
    t=np.arange(num+1)*step;K=max(120,ceil(t[-1]/2)+10)
    z,z2=zeta_pair_grid(t,step,K)
    spectral=z2/z; integrand=np.real(spectral*np.exp(1j*t*log(n)))*np.exp(-t*t/(2*tau*tau))
    def estimate(weights,ds):
        return float(n*n*ds/(tau*sqrt(2*pi))*(2*weights.sum()-weights[0]-weights[-1]))
    result=estimate(integrand,step);coarser=estimate(integrand[::2],2*step)
    k=(n.bit_length()+1)//2
    D=float(4*np.sin(pi*(k-1)*sqrt(max(0,log(n)**2-2*result))/log(n))**2)
    checks=[]
    with mp.workdps(30):
        for j in [0,len(t)//3,len(t)-1]:
            s=2+mp.j*float(t[j]);ref=mp.zeta(s,derivative=2)/mp.zeta(s);checks.append(float(abs(complex(ref)-spectral[j])))
    return {'n':n,'tau_over_n':scale,'height_cutoff':float(t[-1]),'mesh_step':step,'positive_samples':len(t),
            'ordinary_zeta_coefficient':result,'harmonic_reading':D,'coarser_mesh_change':abs(result-coarser),'mpmath_crosscheck_max':max(checks)}


if __name__=='__main__':
    out=[recover(n) for n in [35,143]]
    (Path(__file__).parent/'data'/'ordinary-zeta.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
