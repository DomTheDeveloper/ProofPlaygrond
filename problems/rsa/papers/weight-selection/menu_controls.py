"""Verify the two-neighbor formula and the modular sieve on complete small domains."""
from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import gcd, isqrt
from weight_search import anchor_parameters, anchored, ceiling_root, menu, shell, shell_weight


def primes_to(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [n for n, present in enumerate(flags) if present]


def balanced_pairs(k):
    high = (1<<k)-1
    primes = primes_to(isqrt(2*high))
    for q in primes:
        if q*q >= high:
            break
        left = bisect_left(primes,max(q+1, ((1<<(k-1))+q-1)//q))
        for i in range(left,len(primes)):
            p = primes[i]
            if p>2*q or p*q>high:
                break
            yield p,q


def exhaustive(k,cap):
    allocations = [(a,b) for a in range(1,cap+1) for b in range(1,cap//a+1)]
    rays = sorted((Fraction(b,a),a,b) for a,b in allocations
                  if a<=b<=2*a and gcd(a,b)==1)
    slopes = [s for s,a,b in rays]
    ncases = first = deepest = anchor_hits = shell_hits = total = rejected = 0
    for p,q in balanced_pairs(k):
        if cap >= q:
            raise ValueError("cap must be smaller than every tested prime")
        n = p*q
        starts = [0]+[ceiling_root(4*m*n) for m in range(1,cap+1)]
        brute = min(a*p+b*q-starts[a*b] for a,b in allocations)
        i = bisect_left(slopes,Fraction(p,q))
        neighbors = (rays[i-1],rays[i])
        optimal = min(a*p+b*q-starts[a*b] for _,a,b in neighbors)
        if brute != optimal or (4*cap*brute)**2 >= n:
            raise AssertionError((n,brute,optimal))
        good = menu(n,cap,brute+1)
        if good.pair != (p,q) or good.offset != brute:
            raise AssertionError("actual proper-gcd split disagrees with allocation enumeration")
        gated = menu(n,cap,1)
        raw = menu(n,cap,1,False)
        if (gated.pair,gated.multiplier,gated.offset) != (raw.pair,raw.multiplier,raw.offset):
            raise AssertionError("modular gate changed a result")
        for pair in [anchored(n),shell(n)]:
            if pair is not None and pair != (p,q):
                raise AssertionError("incorrect factor")
        anchor_hits += anchored(n) is not None
        shell_hits += shell(n) is not None
        ncases += 1
        first += brute==0
        deepest = max(deepest,brute)
        total += raw.square_tests
        rejected += gated.rejected
    print(f"bits={k} cap={cap} balanced_products={ncases} first_hits={first} "
          f"max_offset={deepest} raw_squares={total} square_tests_skipped={rejected} "
          f"anchor_hits={anchor_hits} shell_hits={shell_hits}")


def count_anchor(k):
    # Every product in the specified prime windows is checked by its N-only call.
    Q,A,_ = anchor_parameters(1<<(k-1))
    H = isqrt(Q//A)
    primes = primes_to(2*Q)
    q_lo = bisect_left(primes,Q+1)
    q_hi = bisect_left(primes,Q+Q//(32*A)+1)
    products = set()
    labels = set()
    for q in primes[q_lo:q_hi]:
        for b in range((5*A+3)//4,3*A//2+1):
            lo = b*q//A
            i = bisect_left(primes,lo)
            while i<len(primes) and primes[i]<lo+H:
                p = primes[i]
                n = p*q
                if (n in products or n.bit_length()!=k or anchor_parameters(n)!=(Q,A,b)
                        or anchored(n)!=(p,q)):
                    raise AssertionError((p,q,b))
                products.add(n)
                labels.add(b)
                i+=1
    print(f"family_bits={k} products={len(products)} realized_labels={len(labels)} "
          f"available_labels={3*A//2-(5*A+3)//4+1}")


def count_shell(k, expected_count):
    # X = sqrt(2**(k-1)). Integer square roots give exact interval endpoints.
    x_squared = 1 << (k-1)
    lower = isqrt(x_squared)
    upper = isqrt((121*x_squared)//100)
    width = isqrt(isqrt(lower))
    primes = primes_to(upper + isqrt(5*upper) + width)
    weights = []
    for q in primes[bisect_right(primes, lower):bisect_right(primes, upper)]:
        start = q + isqrt(5*q)
        for p in primes[bisect_right(primes, start):bisect_right(primes, start+width)]:
            n = p*q
            if n.bit_length() != k or shell(n) != (p,q):
                raise AssertionError((k,p,q))
            if p+q - ceiling_root(4*n) != 1:
                raise AssertionError("unweighted sum outside raw offset one")
            weights.append(shell_weight(n))
    if len(weights) != expected_count:
        raise AssertionError((k, len(weights), expected_count))
    print(f"shell_bits={k} products={len(weights)} "
          f"minimum_weight={min(weights)} maximum_weight={max(weights)}")


if __name__ == "__main__":
    for bits in (16,20):
        for cap in (4,16,64):
            exhaustive(bits,cap)
    for bits in (32,36,40,42):
        count_anchor(bits)
    for bits, count in ((24,26), (32,551), (40,11506), (42,24640)):
        count_shell(bits, count)
