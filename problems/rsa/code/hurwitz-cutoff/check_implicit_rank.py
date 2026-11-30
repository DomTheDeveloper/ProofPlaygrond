"""Verify the implicit rank formulas and time a fixed-cutoff scaling test."""

import argparse
import json
import platform
from math import gcd, isqrt, prod
from statistics import median
from time import perf_counter

from implicit_rank import LocalMaskRank, ReflectionParity, parity_factors, recurrence_orders
from prefix_rank import PrefixRank, _allowed, _odd_prime, balanced_window
from verify_cutoff import primes_through


POOL = tuple(primes_through(53)[1:])
# Public synthetic fixtures. Only the verifier uses their given factorization.
FIXTURES = (
    (853, 1109), (45233, 87179), (13757327, 18119411),
    (2963527459, 5712306511), (56349970931, 74217034891),
    (758663023177, 1462350464963), (3606398139229, 4749890232001),
    (12138608370683, 23397607439077),
)


def direct_predicate(n, primes):
    squares = [(p, {j*j % p for j in range(p)}) for p in primes]
    def passes(u):
        delta = u*u-n
        return all(delta % p in square for p, square in squares)
    return passes


def cyclic_binary_rank(values):
    """Independent Gaussian elimination on all cyclic shifts of a small bit word."""
    size = len(values)
    mask = (1 << size)-1
    row = sum((v % 2) << i for i, v in enumerate(values))
    basis = {}
    for _ in values:
        pivot = row
        while pivot:
            col = pivot.bit_length()
            if col not in basis:
                basis[col] = pivot
                break
            pivot ^= basis[col]
        row = ((row << 1) & mask) | (row >> (size-1))
    return len(basis)


def local_checks():
    rank_cases = order_cases = product_cases = 0
    for primes in ((), (3,), (5,), (3, 5), (3, 7), (5, 7), (3, 5, 7)):
        m = prod(primes)
        for n in (1, 2, 11, 13, 17, 143):
            if gcd(n, m) != 1:
                continue
            passes = direct_predicate(n, primes)
            word = [int(passes(x)) for x in range(m)]
            modulus, factors = parity_factors(n, primes)
            product = 1
            mask = (1 << modulus)-1
            for exponent, coefficients in factors:
                expanded = 0
                for i in range(coefficients.bit_length()):
                    if (coefficients >> i) & 1:
                        shift = exponent*i % modulus
                        expanded ^= ((product << shift) & mask) | (product >> (modulus-shift))
                product = expanded
            assert modulus == m and product == sum(v << i for i, v in enumerate(word))
            product_cases += 1
            explicit = PrefixRank(n, primes)
            reflection = ReflectionParity(n, primes)
            for bank in (1, 20):
                model = LocalMaskRank(n, primes, width_hint=4*m, block_bits=7, wheel_cap=bank)
                for low in (-2*m-1, -1, 0, m//2, m+2):
                    for length in (0, 1, m//3, (m+1)//2, m-1, m, m+1, 3*m+4):
                        expect = sum(passes(u) for u in range(low, low+length))
                        assert model.count(low, low+length-1) == expect == explicit.count(low, low+length-1)
                        assert reflection.parity(low, low+length-1) == expect % 2
                        rank_cases += 1
            for width in sorted({1, 2, 3, 5, 6, 9, 14, m, m+1, 2*m, 2*m+3}):
                ranks = [sum(word[(t+j) % m] for j in range(width)) for t in range(m)]
                expected = recurrence_orders(n, primes, width)
                assert cyclic_binary_rank(ranks) == expected["binary"]
                if width % m:
                    for p in primes:
                        assert any((ranks[t]-ranks[(t+m//p) % m]) % 2 for t in range(m))
                order_cases += 1
    return dict(interval_checks=rank_cases, binary_rank_checks=order_cases, factored_products_checked=product_cases)


def census():
    pairs = prefixes = 0
    primes = primes_through(isqrt(2*10**6))
    for q in primes:
        if not 101 <= q < 1000:
            continue
        for p in primes:
            if p <= q:
                continue
            n = p*q
            if p > 2*q or n > 10**6:
                break
            low, high = balanced_window(n)
            counter = LocalMaskRank(n, POOL, width_hint=high-low+1)
            u = (p+q)//2
            for x in range(low, high+1):
                assert counter.count(low, x) == int(x >= u)
            pairs += 1
            prefixes += high-low+1
    assert (pairs, prefixes) == (7883, 309563)
    return dict(pairs=pairs, prefixes_individually_checked=prefixes)


def count_halves(n, low, mid, high, cap=None, primes=POOL):
    rank = LocalMaskRank(n, primes, width_hint=high-low+1, wheel_cap=cap)
    return (rank.count(low, mid), rank.count(mid+1, high),
            rank.stride, len(rank.lanes), rank.block)


def timed(function, repeats):
    times = []
    for _ in range(repeats):
        _odd_prime.cache_clear()
        _allowed.cache_clear()
        start = perf_counter()
        result = function()
        times.append(perf_counter()-start)
    return result, round(median(times), 6)


def scaling():
    rows = []
    for q, p in FIXTURES:
        assert _odd_prime(p) and _odd_prime(q) and q < p <= 2*q
        n = p*q
        low, high = balanced_window(n)
        mid = (low+high)//2
        bits = n.bit_length()
        repeats = 3 if bits <= 64 else 1
        def run_index():
            return count_halves(n, low, mid, high)
        (left, right, stride, lanes, block), seconds = timed(run_index, repeats)
        row = dict(bits=bits, n=n, low=low, mid=mid, high=high, width=high-low+1,
                   left=left, right=right, true_side="left" if (p+q)//2 <= mid else "right",
                   stride=stride, lanes=lanes, block_bits=block, repeats=repeats,
                   build_and_both_counts_seconds=seconds,
                   left_window_orders=recurrence_orders(n, POOL, mid-low+1))
        if bits <= 80:
            values, elapsed = timed(lambda: count_halves(n, low, mid, high, 1), repeats)
            assert values[:2] == (left, right)
            row["contiguous_seconds"] = elapsed
        else:
            # Different wheel, different phases, and a fresh partition of the interval.
            alt = LocalMaskRank(n, POOL, width_hint=high-low+1, wheel_cap=15_015, block_bits=49_153)
            assert alt.count(low, high) == left + right
            row["independent_layout_total_checked"] = True
        if bits <= 48:
            def scalar():
                accepts = direct_predicate(n, POOL)
                return tuple(sum(accepts(u) for u in range(a, b+1)) for a, b in ((low,mid),(mid+1,high)))
            values, elapsed = timed(scalar, repeats)
            assert values == (left, right)
            row["scalar_seconds"] = elapsed
        rows.append(row)
    return dict(python=platform.python_version(), machine=platform.machine(), rows=rows)


def isolating_control():
    q, p = FIXTURES[5]
    n = q*p
    low, high = balanced_window(n)
    mid = (low+high)//2
    primes = primes_through(199)[1:]
    def run(cap):
        return count_halves(n, low, mid, high, cap, primes)
    wheel, seconds = timed(lambda: run(None), 1)
    contiguous, baseline = timed(lambda: run(1), 1)
    assert wheel[:2] == contiguous[:2] == (0, 1)
    return dict(n=n, cutoff=199, left=wheel[0], right=wheel[1],
                build_and_both_counts_seconds=seconds, contiguous_seconds=baseline,
                repeats=1, python=platform.python_version(), machine=platform.machine())


def cutoff_sweep():
    # Same predetermined cutoffs on every fixture, independent of the counts.
    extra = ((890604418513, 1231453023137), (813638604589, 1363394418457),
             (14601514416919, 19527326509303))
    rows = []
    for q, p in (*FIXTURES[4:], *extra):
        assert _odd_prime(p) and _odd_prime(q) and q < p <= 2*q
        n = p*q
        low, high = balanced_window(n)
        mid = (low+high)//2
        row = dict(n=n, bits=n.bit_length(), width=high-low+1,
                   true_side="left" if (p+q)//2 <= mid else "right", cutoffs=[])
        previous = (mid-low+1, high-mid)
        for bound in (53, 101, 151, 199):
            primes = primes_through(bound)[1:]
            _allowed.cache_clear()
            _odd_prime.cache_clear()
            start = perf_counter()
            model = LocalMaskRank(n, primes, width_hint=high-low+1)
            ready = perf_counter()
            left, right = model.count(low, mid), model.count(mid+1, high)
            done = perf_counter()
            assert left <= previous[0] and right <= previous[1]
            assert (left if row["true_side"] == "left" else right) >= 1
            row["cutoffs"].append(dict(bound=bound, primes=len(primes), left=left, right=right,
                                       build_seconds=round(ready-start, 6),
                                       both_counts_seconds=round(done-ready, 6),
                                       build_and_both_counts_seconds=round(done-start, 6),
                                       wheel_period=model.stride, wheel_lanes=len(model.lanes),
                                       phase_payload_bits_upper=model.block*sum(p for p, _, _ in model.tables)))
            previous = (left, right)
        rows.append(row)
    return dict(python=platform.python_version(), machine=platform.machine(), rows=rows)


def trace_fiber_checks():
    checked = 0
    for p in POOL:
        squares = {r*r % p for r in range(p)}
        inv_two = pow(2, -1, p)
        for n in range(1, p):
            fiber = [0]*p
            for v in range(1, p):
                fiber[((v + n*pow(v, -1, p))*inv_two) % p] += 1
            for r, size in enumerate(fiber):
                assert 2*int((r*r-n) % p in squares) == size + int(r*r % p == n)
                checked += 1
    return checked


def reflected_example():
    primes = primes_through(199)[1:]
    m = prod(primes)
    n = m-1
    r = (3*pow(4, -1, m)) % m
    r = min(r, m-r)
    low, high = m-r+1, m+r
    parity = ReflectionParity(n, primes)
    # The centered interval has the single fixed point m. The extra endpoint passes
    # because 16*(r^2+1) = 25 locally, up to a multiple of each odd test prime.
    assert parity.parity(low, high-1) == 1 and parity.parity(low, high) == 0
    return dict(modulus=m, n=n, low=low, high=high, width=high-low+1,
                centered_parity=1, one_position_extension_parity=0)


def fixed_pool():
    def order_two(p):
        return next(j for j in range(1,p) if pow(2,j,p) == 1)
    m = prod(POOL)
    assert 3*(1 << 69) >= 50*(2*m+1)
    return dict(primes=list(POOL), modulus=m, minimum_period_mass=prod((p-1)//2 for p in POOL),
                binary_order_lower_bound=prod(order_two(p) for p in POOL),
                bits_guaranteeing_one_period_in_each_half=139)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scaling", action="store_true", help="time the larger windows")
    parser.add_argument("--cutoffs", action="store_true", help="measure the same four cutoffs on seven fixtures")
    parser.add_argument("--control", action="store_true", help="time both layouts on the isolating 80-bit case")
    args = parser.parse_args()
    if args.control:
        results = isolating_control()
    elif args.cutoffs:
        results = cutoff_sweep()
    elif args.scaling:
        results = scaling()
    else:
        results = dict(census=census(), finite=local_checks(), fixed_pool=fixed_pool(), reflection=reflected_example(),
                       local_trace_identities=trace_fiber_checks())
    print(json.dumps(results, indent=2))
