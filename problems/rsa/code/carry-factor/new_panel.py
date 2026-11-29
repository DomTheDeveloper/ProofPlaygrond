"""A third, independent small panel generated after the public search rules were fixed."""
import csv
import json
from collections import defaultdict
from math import isqrt
from pathlib import Path
from random import Random

from carry_math import decode
from combined import earlier_stage, load_model
from public_models import near_center_factor, ranked_masks, scalar_factor

ROOT = Path(__file__).resolve().parent
SEED = 0xC411_2026_1128


def prime_source(width, rng, trial_primes):
    while True:
        x=rng.randrange((1 << (width-1)) + 1, 1 << width, 2)
        for ell in trial_primes:
            if ell*ell > x:
                return x
            if x%ell == 0:
                break
        else:
            return x


def main():
    sieve = bytearray(b'\1')*65536
    sieve[:2] = b'\0\0'
    for i in range(2,isqrt(len(sieve)-1)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((len(sieve)-1-i*i)//i+1)
    trial_primes=[i for i,v in enumerate(sieve) if v]
    with (ROOT/'fixtures.csv').open() as f:
        seen = {int(r['N']) for r in csv.DictReader(f)}
    rng = Random(SEED)
    mdl = load_model()
    totals=defaultdict(lambda: dict(n=0, earlier=0, scalar=0, centered=0, ranked=0, combined=0))
    with (ROOT/'new-panel.csv').open('w') as f:
        out=csv.writer(f)
        out.writerow(['bits','N','p','q','earlier','scalar','centered','ranked','combined','scalar_tests'])
        for bits in range(24,65,8):
            count=0
            while count<64:
                p=prime_source(bits//2,rng,trial_primes)
                q=prime_source(bits//2,rng,trial_primes)
                n=p*q
                if p==q or n.bit_length()!=bits or n in seen:
                    continue
                seen.add(n)
                earlier=earlier_stage(n)
                scalar,budget=scalar_factor(n,bits//2)
                centered=near_center_factor(n,bits//2,budget)
                learned=decode(n,bits//2,ranked_masks(n,bits//2,mdl))[0]
                assert all(pair is None or pair==tuple(sorted((p,q))) for pair in (earlier,scalar,centered,learned))
                hits=[int(bool(a)) for a in (earlier,scalar,centered,learned)]
                union=int(any(hits))
                out.writerow([bits,n,min(p,q),max(p,q),*hits,union,budget])
                for group in (str(bits),'all'):
                    totals[group]['n']+=1
                    for key,hit in zip(('earlier','scalar','centered','ranked','combined'),[*hits,union]):
                        totals[group][key]+=hit
                count+=1
    (ROOT/'new-panel-results.json').write_text(json.dumps(dict(totals),indent=2)+'\n')
    print(totals['all'])


if __name__=='__main__':
    main()
