"""Numerical checks of continuous envelopes. The asymptotic proof is in README."""
from math import exp, log, sqrt

def ratio_at_max(c, logk):
    # y=ln ln N. The logarithm of k f'(exp(y)) decreases for y>=1.
    def eq(y):
        return log(c/3)+logk+(2.0/3)*(log(y)-y)+log(1+2/y)
    low,hi=1.0,2.0
    while eq(hi)>0: hi*=2
    for _ in range(80):
        mid=(low+hi)/2
        if eq(mid)>0: low=mid
        else: hi=mid
    y=(low+hi)/2
    return exp(y-1.5*logk-log(logk))*2*(y-1)/(y+2)

for c in (2.97,105):
    limit=c**1.5/sqrt(3)
    ratios=[ratio_at_max(c,logk)/limit for logk in (10,100,1000,10000)]
    assert abs(ratios[-1]-1)<0.003 and abs(ratios[-1]-1)<abs(ratios[0]-1)
    print(f"c={c:g}, limiting coefficient {limit:.8f}, normalized ratios {ratios}")
