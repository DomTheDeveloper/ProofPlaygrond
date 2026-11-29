"""Classify the six-member obstructions on the first six primes using exact gcds."""
from itertools import combinations, combinations_with_replacement
from math import gcd


def common_gcd(triple):
    a, b, c = triple
    value = gcd(a, b)
    return value if value == gcd(a, c) == gcd(b, c) else None


def triangle(primes):
    return {p*q for p, q in combinations(primes, 2)}


if __name__ == "__main__":
    primes = (2, 3, 5, 7, 11, 13)
    products = sorted(p*q for p, q in combinations_with_replacement(primes, 2))
    obstructions = set()
    families = 0
    for family in combinations(products, 6):
        families += 1
        if not any(common_gcd(t) for t in combinations(family, 3)):
            obstructions.add(frozenset(family))
    predicted = {
        frozenset(triangle(side) | triangle(set(primes) - set(side)))
        for side in combinations(primes, 3)
    }
    assert families == 54264 and obstructions == predicted and len(predicted) == 10
    print(f"{families} families; {len(obstructions)} obstructions")
    for family in sorted(sorted(family) for family in obstructions):
        print(*family)
