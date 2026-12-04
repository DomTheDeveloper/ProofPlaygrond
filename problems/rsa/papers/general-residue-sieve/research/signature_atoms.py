"""Refine the factors of a squarefree N by the prime-divisibility signature of supplied tests."""
import argparse
import itertools
import json
from math import gcd, prod


def signature_blocks(n, residues):
    """Return every occupied signature and the product of its primes, in observed bit order.

    The first test supplies the high bit. The input requires no list of primes.
    For squarefree n the outputs are the complete Boolean atoms. A composite
    terminal block is possible if multiple primes have the same observations.
    """
    if n < 2:
        raise ValueError("n must exceed one")
    blocks = {0: n}
    for value in residues:
        next_blocks = {}
        for prefix, block in blocks.items():
            yes = gcd(block, value)
            no = block // yes
            if no > 1:
                next_blocks[2*prefix] = no
            if yes > 1:
                next_blocks[2*prefix+1] = yes
        blocks = next_blocks
    return blocks


def reference(primes, values):
    labels = {}
    for p in primes:
        bits = 0
        for t in values:
            bits = 2*bits + int(t % p == 0)
        labels[bits] = labels.get(bits, 1)*p
    return labels


def verify():
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    n = prod(primes)
    divisors = [prod(el for el, included in zip(primes, mask) if included)
                for mask in itertools.product((False, True), repeat=len(primes))]
    checked = 0
    for values in itertools.product(divisors, repeat=2):
        assert signature_blocks(n, values) == reference(primes, values)
        checked += 1
    for values in ([], [0], [-2*n, n, 0], [-15, 14, 0, -15]):
        assert signature_blocks(n, values) == reference(primes, values)
    fixture = 5*7*11*13*17
    examples = []
    for exponents in ((4, 6, 10), (4, 6, 10, 8)):
        values = [pow(2, e, fixture)-1 for e in exponents]
        blocks = signature_blocks(fixture, values)
        assert blocks == reference((5, 7, 11, 13, 17), values)
        examples.append(dict(exponents=exponents, blocks=blocks))
    return dict(eight_prime_test_pairs=checked, edge_cases=4, example_N=fixture,
                example_base=2, examples=examples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", nargs="?", type=int)
    parser.add_argument("residues", nargs="*", type=int)
    parser.add_argument("--verify", action="store_true")
    opts = parser.parse_args()
    if opts.verify:
        out = verify()
    elif opts.N is None:
        parser.error("supply N and any test residues, or use --verify")
    else:
        out = signature_blocks(opts.N, opts.residues)
    print(json.dumps(out, indent=2))
