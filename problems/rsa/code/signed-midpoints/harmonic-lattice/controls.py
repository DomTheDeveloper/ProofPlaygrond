"""Generate four mathematical positive controls whose larger factor is near the public midpoint."""
import hashlib
import json
import secrets
from math import isqrt
from pathlib import Path
from sympy import isprime
from generate import candidate_prime


def make_controls():
    U=(1<<1024)-1
    products,answers={},{}
    for sign in [-1,1,-1,1]:
        while True:
            p=candidate_prime(1024)
            if not (7*U//8 < p < 15*U//16):
                continue
            center=(2*p-U)**2//p
            while True:
                delta=(1<<404) | secrets.randbits(404)
                q=(center+sign*delta)|1
                if isprime(q):
                    break
            n=p*q
            cutoff=(isqrt(n-1)+1+U)//2
            if n.bit_length()==2048 and q.bit_length()==1024 and 2**339 < abs(p-cutoff) < 2**408:
                break
        key=hashlib.sha256(str(n).encode()).hexdigest()[:14]
        products[key]=str(n);answers[key]=[str(p),str(q)]
    return products,answers


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('new_directory',type=Path)
    path=parser.parse_args().new_directory
    path.mkdir(parents=True,exist_ok=False)
    for filename,rows in zip(['control-products','control-answers'],make_controls()):
        (path/(filename+'.json')).write_text(json.dumps(rows,indent=2)+'\n')
