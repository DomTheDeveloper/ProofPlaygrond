"""Search a bounded family of balanced public examples, storing Proth certificates independent of the solver."""
import json
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from flint import fmpz
from order_exception import recover


def witness(n):
    for a in range(2, 64):
        if pow(a, (n-1)//2, n) == n-1:
            return a
    raise ValueError("no certificate in small public base range")


def make_row(exponent, cap=2000000):
    start = perf_counter()
    # h = odd k times 2^exponent and p=2h+1, q=3h+1.
    base = 1 << exponent
    flags = bytearray([1])*(cap+1)
    flags[::2] = bytes((cap//2)+1)
    for ell in range(3, 4097, 2):
        if any(ell%d == 0 for d in range(3, isqrt(ell)+1, 2)):
            continue
        for c in (2,3):
            rc = c*pow(2,exponent,ell) % ell
            if rc:
                off = -pow(rc, -1, ell) % ell
                flags[off::ell] = bytes((cap-off)//ell+1)
    for odd, keep in enumerate(flags):
        if not keep:
            continue
        h = odd*base
        p,q = 2*h+1,3*h+1
        if not (fmpz(p).is_probable_prime() and fmpz(q).is_probable_prime()):
            continue
        witnesses = [witness(p),witness(q)]
        assert odd < 2**(exponent+1) and 3*odd < 2**exponent
        assert gcd(p-1,q-1)==h
        n=p*q
        setup=perf_counter()-start
        online=perf_counter()
        pair=recover(n,6)
        cost=perf_counter()-online
        assert pair==(p,q)
        return dict(product_bits=n.bit_length(),exponent=exponent,k=odd,proth_witnesses=witnesses,
                    product_hex=hex(n),setup_seconds=setup,online_seconds=cost,cofactor_cap=6,
                    recovered_hex=list(map(hex,pair)))
    return dict(exponent=exponent,cap=cap,status="generation window exhausted")


if __name__=="__main__":
    import argparse
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--exponents",nargs="+",type=int,default=[240,496,1008])
    cli.add_argument("--output",type=Path,required=True)
    args=cli.parse_args()
    rows=[]
    for exponent in args.exponents:
        row=make_row(exponent)
        rows.append(row)
        args.output.write_text(json.dumps(rows,indent=2)+"\n")
        print(exponent,row.get("product_bits"),row.get("k"),row.get("setup_seconds"),row.get("online_seconds"),flush=True)
