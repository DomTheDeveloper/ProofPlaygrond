"""Try product-dependent multipliers on the supplied synthetic controls."""
import json
from math import gcd, isqrt
from pathlib import Path
from upper_word import split


def search(n):
    bits=n.bit_length()
    inv=pow(n,-1,1<<(2*bits))
    stats={'direct_hit':split(n) is not None,'tests':0,'split_multiples':0,
           'original_hits':0,'square_tests_passing':0,'first_hit_width':None}
    for h in range(1,bits+1):
        H=1<<h
        # Set v_2(m*n+1) = h, or prescribe the entire 2h-bit product low word.
        m0=((H-1)*inv)%(2*H)
        ms={m0+2*H*i for i in range(4)}
        offsets={1}
        if h>=4:
            offsets.add(1+(H>>3))
        for c in offsets:
            base=((H*c-1)*inv)%(H*H)
            ms.update((base,base+H*H))
        for m in sorted(ms):
            value=m*n
            assert (value+1)&-(value+1)==H
            w,c=divmod((value+1)//H,H)
            disc=c*c+4*w
            stats['square_tests_passing']+=int(isqrt(disc)**2==disc)
            pair=split(value)
            stats['tests']+=1
            stats['split_multiples']+=int(pair is not None)
            ds=[gcd(m,n)]
            if pair:
                ds.extend(gcd(a,n) for a in pair)
            if any(1<d<n for d in ds):
                stats['original_hits']+=1
                if stats['first_hit_width'] is None:
                    stats['first_hit_width']=h
    return stats


def main():
    here=Path(__file__).resolve().parent
    cases=json.loads((here/'controls.json').read_text())
    rows=[]
    for row in cases:
        n=int(row['n'])
        if n.bit_length()==2048:
            rows.append(dict(family=row['family'],index=row['index'],**search(n)))
    print(json.dumps(rows,indent=2))


if __name__=='__main__':
    main()
