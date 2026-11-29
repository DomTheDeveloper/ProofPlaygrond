"""Cross-check each prefix by the numerators of its convergents using FLINT integers."""
import argparse,json
from math import gcd
from pathlib import Path
from flint import fmpz

HERE=Path(__file__).resolve().parent


def verify(input_file):
    data=json.loads(input_file.read_text())
    n=fmpz(int(data['n']))
    checks=[]
    for r in data['runs']:
        d=n*r['m']
        root=d.isqrt()
        p,q=fmpz(0),fmpz(1)
        previous,h=fmpz(0),fmpz(1)
        prod=fmpz(1)
        old,lower=1,0
        shift=0
        for _ in range(r['checked']):
            digit=(root+p)//q
            p=digit*q-p
            q=(d-p*p)//q
            previous,h=h,(digit*h+previous)%n
            prod=(prod*h)%n
            old,lower=lower,int(digit)*lower+old
            drop=lower.bit_length()-160
            if drop>0:
                old>>=drop
                lower>>=drop
                shift+=drop
        length=r['checked']
        sign=-1 if (length*(length+1)//2)%2 else 1
        assert int(sign*prod*prod%n)==int(r['product_mod_n'])
        assert gcd(int(prod),int(n))==1
        assert (int(p),int(q))==(int(r['final_p']),int(r['final_q']))
        assert shift+lower.bit_length()==r['denominator_lower_bits']
        checks.append(dict(m=r['m'],positions=length,numerator_product=str(prod),
                           independent_denominator_lower_bits=shift+lower.bit_length()))
    return dict(label=data['label'],checks=checks)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('receipt',type=Path)
    args=ap.parse_args()
    print(json.dumps(verify(args.receipt),indent=2))
