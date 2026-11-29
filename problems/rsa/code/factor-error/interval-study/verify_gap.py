"""Independent check in Fermat's A coordinate using a periodic square sieve."""
import json
from math import isqrt,prod
from pathlib import Path

here=Path(__file__).resolve().parent


def check(n, claimed):
    start=isqrt(n-1)+1
    steps=claimed['ordinary_fermat_positions_settled']
    stop=start+steps
    moduli=(64,9,5,7,11,13,17)
    period=prod(moduli)
    mask=bytearray(b'\x01')*period
    for m in moduli:
        squares={r*r%m for r in range(m)}
        for r in range(m):
            if (r*r-n)%m not in squares:
                entries=(period-1-r)//m+1
                mask[r::m]=bytes(entries)
    r=mask.find(b'\x01')
    count=0
    while r!=-1:
        first=start+(r-start)%period
        for a in range(first,stop,period):
            difference=a*a-n
            root=isqrt(difference)
            assert root*root!=difference
            count+=1
        r=mask.find(b'\x01',r+1)
    assert claimed['first_untested_sum']==2*stop
    d=4*(stop*stop-n)
    gap=isqrt(d-1)+1 if d else 0
    gap+=gap%2
    assert claimed['minimum_even_gap']==gap
    return {'ordinary_fermat_positions_checked':steps,'independent_square_tests':count,'gap_lower_bound':gap}


if __name__=='__main__':
    n=int(json.loads((here/'cases.json').read_text())['21']['N'])
    claimed=json.loads((here/'gap_result.json').read_text())
    result=check(n,claimed)
    (here/'gap_verification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
