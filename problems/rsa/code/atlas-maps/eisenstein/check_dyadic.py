"""Test semiprimes at widely different factor sizes with explicit residue inputs."""
import csv
from dataclasses import asdict
from itertools import combinations
from math import gcd
from pathlib import Path

from sympy import nextprime, primerange

from native import native_lll
from residue_tradeoff import compatible, dyadic_search


def main():
    rows=[]
    with native_lll() as red:
        pairs=list(combinations(map(int,primerange(5,40)),2))
        for q,p in pairs:
            n=q*p
            for modulus,u in ((1,0),(2,p%2),(13,p%13)):
                if gcd(n,modulus)>1:continue
                found,_=dyadic_search(n,modulus,[u],reducer=red)
                assert found==[q],(n,modulus,found,q)
        for x,y in ((7,17),(13,19),(17,17),(6,29),(9,26),(3,37)):
            q=int(nextprime(2**(x-1)+5))
            p=int(nextprime(2**(y-1)+619))
            n=p*q
            moduli=[l for l in (3,5,7,11) if n%l]
            modulus,classes=compatible(n,moduli,p+q)
            for mode,c in (('larger residue',[p%modulus]),('sum residue',classes)):
                found,s=dyadic_search(n,modulus,c,rank=5,reducer=red)
                assert found==[q],(n,modulus,found,q)
                rows.append(dict(N=n,smaller=q,larger=p,M=modulus,hint=mode,
                                 argument=p%modulus if mode=='larger residue' else (p+q)%modulus,
                                 rank=5,returned=found[0],**asdict(s)))
    with Path(__file__).with_name('dyadic_trials.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
    print(f"{len(pairs)} small prime pairs checked at the proof rank; "
          f"{len(rows)} larger runs at rank five.")


if __name__=='__main__':
    main()
