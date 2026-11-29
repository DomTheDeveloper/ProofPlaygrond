"""Independent sample using actual convergent numerators, including the largest multiplier."""
import json
from math import gcd
from pathlib import Path
from flint import fmpz


def check(data):
    n=fmpz(int(data['n']))
    selected={2,3,10,7,max(row['m'] for row in data['runs'])}
    rows=[]
    for row in data['runs']:
        m=row['m']
        if m not in selected: continue
        d=m*n; root=d.isqrt(); p,q=fmpz(0),fmpz(1)
        prev,h=fmpz(0),fmpz(1); product=fmpz(1); reflections=0
        for _ in range(row['checked']):
            digit=(root+p)//q; p=digit*q-p; q=(d-p*p)//q
            prev,h=h,(digit*h+prev)%n
            product=product*h%n
            reflections+=int((2*p)%q==0)
        length=row['checked']
        sign=-1 if (length*(length+1)//2)%2 else 1
        assert int(sign*product*product % n)==int(row['product_mod_n'])
        assert gcd(int(product),int(n))==1
        assert (int(p),int(q),reflections)==(int(row['final_p']),int(row['final_q']),row['center_hits'])
        rows.append(dict(m=m,checked=length,numerator_product=str(product),reflections=reflections))
    assert len(rows)==len(selected)
    return rows


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('target-prefix.json').read_text())
    print(json.dumps(check(data),indent=2))
