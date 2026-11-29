"""One-sided factor-error bounds from the fixed, publicly verifiable polynomials."""

from decimal import Decimal, localcontext
import json
from math import comb
from pathlib import Path
from verify import verify_centers,certify_polynomials

HERE=Path(__file__).resolve().parent


def endpoint(center, coeff, power, sign, start):
    degree=len(coeff)-1
    base=[comb(power,j)*center**(power-j) if j<=power else 0 for j in range(degree+1)]
    weights=[[comb(degree-j,k-j) for j in range(k+1)] for k in range(degree+1)]
    def positive(radius):
        if radius>=center: return False
        # Multiply each polynomial by (1+t)^degree and substitute
        # x=sign*radius*t/(1+t). Every coefficient of both signs must be positive.
        powers=[(sign*radius)**j for j in range(degree+1)]
        a=[v*x for v,x in zip(base,powers)]
        b=[v*x for v,x in zip(coeff,powers)]
        for w in weights:
            lower=sum(scale*value for scale,value in zip(w,a))
            delta=sum(scale*value for scale,value in zip(w,b))
            if lower<=abs(delta): return False
        return True
    low=start;assert positive(low)
    high=2*low
    while positive(high): low,high=high,2*high
    # A relative tolerance below 2^-34 suffices for the reported scientific notation.
    for _ in range(36):
        middle=(low+high)//2
        if positive(middle): low=middle
        else: high=middle
    assert positive(low)
    return low


def run():
    centers=verify_centers()
    validated=certify_polynomials(centers)
    best={}
    all_windows={}
    for file,meta in validated.items():
        data=json.loads((HERE/file).read_text())
        c=list(map(int,data['coefficients']));p=int(data['center']);m=data['power'];start=int(meta['radius'])
        low=endpoint(p,c,m,-1,start);high=endpoint(p,c,m,1,start)
        all_windows[file]={'left_radius':str(low),'right_radius':str(high)}
        k=meta['estimate']
        group=best.setdefault(k,{'center':str(p),'left_radius':'0','right_radius':'0'})
        for direction,radius in [('left',low),('right',high)]:
            if radius>int(group[direction+'_radius']):
                group[direction+'_radius']=str(radius)
                group[direction+'_polynomial']=file
    mid=best['midpoint-floor'];p=int(mid['center'])
    with localcontext() as dc:
        dc.prec=85
        z=Decimal(min(int(mid['left_radius']),int(mid['right_radius'])))/Decimal(p+1)
        ratio=100*(2*z-z*z)
    out={'by_estimate':best,'polynomial_checks':all_windows,'midpoint_minimum_absolute_ratio_error_percent':str(ratio)}
    (HERE/'directional-bounds.json').write_text(json.dumps(out,indent=2)+'\n')
    for k,row in best.items():
        print(k,*(f'{Decimal(row[d+"_radius"]):.8E}' for d in ['left','right']),flush=True)
    print('minimum absolute midpoint ratio error in percent',f'{ratio:.8E}')
    return out


if __name__=='__main__':run()
