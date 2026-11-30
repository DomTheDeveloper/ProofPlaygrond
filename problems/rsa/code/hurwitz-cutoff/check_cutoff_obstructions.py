"""Certify opposite-side survivors on two fixed balanced products."""

import json
from math import isqrt, lcm

from implicit_rank import LocalMaskRank
from prefix_rank import _odd_prime, balanced_window
from verify_cutoff import primes_through


CUTOFF = 251
# Lukes, Patterson and Williams, Some results on pseudosquares, Table 4.1.
PSEUDOSQUARE = 6_384_991_873_059_836_689
# q, p, false survivor. The true survivor follows from the fixture factors.
CASES = (
    (7_400_001_703, 8_217_336_437, 8_197_151_670),
    (12_429_934_971_582_673, 23_752_234_280_395_139, 17_182_512_259_128_894),
)


def common_square_root(d, cutoff):
    residue, modulus = 0, 1
    for prime in primes_through(cutoff):
        power = prime
        while power*prime <= cutoff:
            power *= prime
        root = next(i for i in range(power) if (i*i-d) % power == 0)
        correction = ((root-residue)*pow(modulus, -1, power)) % power
        residue += modulus*correction
        modulus *= power
    assert modulus == lcm(*range(1, cutoff+1))
    assert all((residue*residue-d) % m == 0 for m in range(1, cutoff+1))
    return residue, modulus


def certificates():
    d = PSEUDOSQUARE
    lower_root = isqrt(d)
    assert lower_root**2 < d < (lower_root+1)**2
    root, modulus = common_square_root(d, CUTOFF)
    first_rejecting_prime = 257
    assert primes_through(first_rejecting_prime)[-2:] == [CUTOFF, first_rejecting_prime]
    assert all((z*z-d) % first_rejecting_prime for z in range(first_rejecting_prime))
    cases = []
    for q, p, false in CASES:
        assert _odd_prime(q) and _odd_prime(p) and q < p <= 2*q
        n = p*q
        true = (q+p)//2
        low, high = balanced_window(n)
        mid = (low+high)//2
        assert low <= min(true, false) <= max(true, false) <= high
        assert (true <= mid) != (false <= mid)
        assert true**2-n == ((p-q)//2)**2 and false**2-n == d
        cases.append(dict(n=n, bits=n.bit_length(), q=q, p=p, low=low, mid=mid,
                          high=high, true_survivor=true, false_survivor=false,
                          true_side="left" if true <= mid else "right"))
    small = cases[0]
    rank = LocalMaskRank(small["n"], primes_through(CUTOFF)[1:],
                         width_hint=small["high"]-small["low"]+1)
    small["left_count"] = rank.count(small["low"], small["mid"])
    small["right_count"] = rank.count(small["mid"]+1, small["high"])
    assert (small["left_count"], small["right_count"]) == (1, 1)
    next_rank = LocalMaskRank(small["n"], primes_through(first_rejecting_prime)[1:],
                              width_hint=small["high"]-small["low"]+1)
    small["counts_at_next_prime"] = [next_rank.count(small["low"], small["mid"]),
                                     next_rank.count(small["mid"]+1, small["high"])]
    assert small["counts_at_next_prime"] == [1, 0]
    return dict(cutoff=CUTOFF, first_rejecting_prime=first_rejecting_prime,
                nonsquare=d, floor_sqrt=lower_root,
                common_root=root, common_modulus=modulus, witnesses=cases)


if __name__ == "__main__":
    print(json.dumps(certificates(), indent=2))
