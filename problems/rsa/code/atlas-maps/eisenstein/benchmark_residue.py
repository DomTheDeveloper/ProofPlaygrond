"""Measure the effect of supplying actual factor or sum residues. Seed is public."""
import csv
import json
from dataclasses import asdict
from math import gcd
from pathlib import Path
from random import Random
from time import perf_counter

from sympy import nextprime, primerange

from native import native_lll
from residue_tradeoff import compatible, residue_search

OUT = Path(__file__).parent


def main():
    rows = []
    rng = Random(413181)
    with native_lll() as red:
        for bits in (16,20,24,32,64):
            p,q = sorted((int(nextprime(rng.randrange(2**(bits-1),2**bits-1024)))
                          for _ in range(2)),reverse=True)
            n = p*q
            assert p!=q and p*p<=4*n
            moduli = []
            modulus = 1
            # 1/12 for the main study, 1/4 for a separate 128-bit check.
            inv_power = 12 if bits<64 else 4
            for ell in primerange(3,200):
                if modulus**inv_power >= n:break
                if gcd(n,int(ell))==1:
                    moduli.append(int(ell))
                    modulus *= int(ell)
            mod,roots = compatible(n,moduli,(p+q)%modulus)
            assert modulus==mod and p%mod in roots and q%mod in roots
            settings = [('factor residue',modulus,[p%modulus],str(p%modulus))]
            if bits <= 24:
                settings = [('no residue',1,[0],'')] + settings
            if bits <= 32:
                settings.append(('sum residue',modulus,roots,str((p+q)%modulus)))
            for mode,modulus_here,classes,extra in settings:
                start = perf_counter()
                m = 2
                found,s = residue_search(n,modulus_here,classes,m,reducer=red)
                sec = perf_counter()-start
                assert found==[p],(mode,n,found,p)
                row = dict(prime_bits=bits,N=n,N_bits=n.bit_length(),larger=p,smaller=q,
                           hint=mode,M=modulus_here,hint_value=extra,primorial_target='1/'+str(inv_power),
                           m=m,returned=found[0],seconds=sec,**asdict(s))
                rows.append(row)
                print(f"{n.bit_length()} bits: {mode}, M={modulus_here}, classes={s.classes},"
                      f" certificates={s.certificates}, {sec:.2f}s",flush=True)
    with (OUT/'residue_trials.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
    (OUT/'residue_summary.json').write_text(json.dumps(rows,indent=2)+'\n')


if __name__=='__main__':
    main()
