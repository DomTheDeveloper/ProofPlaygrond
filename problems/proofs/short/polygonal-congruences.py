"""Compare the residue classification with exact enumeration of nonnegative indices."""
from fractions import Fraction
from itertools import combinations_with_replacement, product


def verify_primitive():
    for coefficients in product((1, 3, 5, 7), repeat=3):
        observed = {sum(a*x*x for a, x in zip(coefficients, xs)) % 8
                    for xs in product(range(4), repeat=3) if any(x % 2 for x in xs)}
        missing = {0, 4, (4+sum(coefficients)) % 8}
        same = len({a % 4 for a in coefficients}) == 1
        assert set(range(8)) - observed == (missing if same else set())


def check(mod, orders):
    full = (1 << mod) - 1
    images = {m: {(x + (m-2)*x*(x-1)//2) % mod for x in range(2*mod)}
              for m in orders}
    tested = 0
    for triple in combinations_with_replacement(orders, 3):
        bits = 1
        for m in triple:
            updated = 0
            for shift in images[m]:
                updated |= ((bits << shift) | (bits >> (mod-shift))) & full
            bits = updated
        expected = full
        if all(m % 8 == triple[0] % 8 and m % 4 == 0 for m in triple):
            coeff = [m//2-1 for m in triple]
            offset = sum(Fraction((m//4-1)**2, a) for m,a in zip(triple,coeff))
            step = 1
            while mod % (8*step) == 0:
                period = 8*step
                residue = (step*(4+sum(coeff)) -
                           offset.numerator*pow(offset.denominator,-1,period)) % period
                for n in range(residue,mod,period):
                    expected &= ~(1 << n)
                step *= 4
        assert bits == expected, (mod,triple)
        tested += 1
    return tested


if __name__ == '__main__':
    verify_primitive()
    tests = sum(check(q,range(3,20)) for q in (2,3,4,5,7,8,9,16,24,32,40,64,72,96,128))
    print(f"64 primitive coefficient triples and {tests} full residue images verified.")
