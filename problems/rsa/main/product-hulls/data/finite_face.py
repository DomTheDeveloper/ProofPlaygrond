"""Generate the two-selector face with proven small primes and explicit product coordinates."""
from itertools import product
from math import isqrt
from pathlib import Path
import csv

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
def lift(residue, prefix, width=20):
    start=prefix<<(width-3)
    stop=(prefix+1)<<(width-3)
    return next(n for n in range(start+(residue-start)%512,stop,512) if prime(n))
def rows():
    for a,b,c,d in product(range(2),repeat=4):
        p=lift(1+2*a+4*b,7)
        q=lift(1+8*c+64*d,6)
        n=p*q
        z=tuple((n>>i)&1 for i in (4,7,5,8))
        assert z==(a*c,a*d,b*c,b*d) and p>q and n.bit_length()==40
        yield [a,b,c,d,p,q,n,*z,a+c-2*a*c+b+d-2*b*d]

if __name__=="__main__":
    with Path(__file__).with_name("finite-face.csv").open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow("x1 x2 y1 y2 p q product z11 z12 z21 z22 h".split())
        writer.writerows(rows())
