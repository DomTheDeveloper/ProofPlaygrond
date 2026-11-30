"""Replay the binary reduction and the elementary estimate on finite inputs."""
from itertools import product

def check_binary_reduction():
    hits = []
    for root in range(1, 100_001):
        square = root * root
        bits = bin(square)[2:]
        qualifies = bits.count("0") <= 3
        gap = (1 << len(bits)) - square - 7
        # With three zeros the third position is above the forced suffix 001.
        represented = gap == 0 or (gap >= 8 and gap.bit_count() == 1)
        classified = root in (1, 2) or (root % 2 == 1 and represented)
        assert qualifies == classified
        if qualifies:
            hits.append(root)
    print("Qualifying roots through 100000:", hits)

def check_power_estimate():
    cases = 0
    for degree, x, upper in product(range(2, 11, 2), range(32), range(1, 65)):
        if x >= upper:
            continue
        difference = upper**degree - x**degree
        quotient = sum(upper**(degree-1-i) * x**i for i in range(degree))
        assert difference == (upper-x) * quotient
        assert (upper-x) * upper**(degree-1) <= difference
        cases += 1
    print("Exact real-place factorization checks:", cases)

if __name__ == "__main__":
    check_binary_reduction()
    check_power_estimate()
