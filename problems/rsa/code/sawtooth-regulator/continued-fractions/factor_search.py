"""Try ordinary continued-fraction numerators on a decimal product; return only checked factors."""
import argparse,json
from math import gcd,isqrt
from pathlib import Path


def search(n,steps,multipliers=(1,),batch=128):
    if n<2 or steps<1 or batch<1:
        raise ValueError('expected a product above one and positive step and batch limits')
    if n%2==0 and n>2:
        return dict(factors=[2,n//2],reason='even product')
    root=isqrt(n)
    if root*root==n:
        return dict(factors=[root,root],reason='square product')
    trials=[]
    for m in multipliers:
        if m<1:
            raise ValueError('expected a positive multiplier')
        common=gcd(n,m)
        if 1<common<n:
            return dict(factors=sorted([common,n//common]),reason='multiplier gcd')
        d=m*n
        r=isqrt(d)
        if common!=1 or r*r==d:
            continue
        p,q=0,1
        block=1
        norms=[]
        for i in range(steps):
            digit=(r+p)//q
            p=digit*q-p
            q=(d-p*p)//q
            norms.append(q)
            block=block*q%n
            if len(norms)==batch or i+1==steps:
                if gcd(block,n)>1:
                    for j,value in enumerate(norms):
                        f=gcd(value,n)
                        if 1<f<n:
                            return dict(factors=sorted([f,n//f]),multiplier=m,
                                        position=i+2-len(norms)+j,complete_quotient_norm=value)
                block=1
                norms.clear()
        trials.append(dict(multiplier=m,positions=steps))
    return dict(factors=None,trials=trials)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('number',help='a decimal integer or a text file containing it')
    parser.add_argument('--steps',type=int,default=100000)
    parser.add_argument('--multipliers',type=int,nargs='+',default=[1])
    args=parser.parse_args()
    text=args.number if args.number.isdecimal() else Path(args.number).read_text().strip()
    print(json.dumps(search(int(text),args.steps,args.multipliers),indent=2))
