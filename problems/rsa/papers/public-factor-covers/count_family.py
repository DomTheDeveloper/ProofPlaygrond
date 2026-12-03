"""Count the first-checkpoint prime-pair family at a specified small bit width."""
import argparse
from bisect import bisect_right
from math import isqrt


def primes_through(limit):
    mark = bytearray([1])*(limit+1)
    mark[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if mark[p]:
            mark[p*p::p] = bytes((limit-p*p)//p + 1)
    return [i for i, flag in enumerate(mark) if flag]


def count_family(k, verify):
    if k < 4:
        raise ValueError("expected at least four bits")
    scale = 1 << (k-2)
    bottom = isqrt(scale)
    top = isqrt(25*scale)//4
    span = isqrt(bottom)
    primes = primes_through(2*top+span)
    count = 0
    for q in primes[bisect_right(primes,bottom):bisect_right(primes,top)]:
        left, right = bisect_right(primes,2*q), bisect_right(primes,2*q+span)
        count += right-left
        if verify:
            for p in primes[left:right]:
                n = p*q
                s = isqrt(8*n-1)+1
                d = isqrt(s*s-8*n)
                if not (n.bit_length()==k and s==p+2*q and d==p-2*q and
                        (s-d)//4==q and (s+d)//2==p):
                    raise ArithmeticError("weighted midpoint or bit width failed")
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", type=int)
    parser.add_argument("--verify", action="store_true", help="check each product and both factors")
    args = parser.parse_args()
    print(count_family(args.bits,args.verify))
