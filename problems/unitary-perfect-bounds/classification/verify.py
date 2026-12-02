"""Exact one-sided exclusions for twelve-component unitary perfect numbers."""
from bisect import bisect_left
from functools import lru_cache
from math import gcd, isqrt, prod
from collections import Counter
from pathlib import Path
from sympy import isprime, integer_nthroot, perfect_power, factorint
from upper import cap

TABLE = {int(line.split()[0]): list(map(int, line.split()[1:])) for line in Path(
    __file__).with_name("split_hints.txt").read_text().splitlines()}

SIEVE = 60_000
LIMIT = 24_000


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b'\x00\x00'
    for i in range(2, isqrt(n) + 1):
        if sieve[i]:
            sieve[i*i::i] = bytes((n-i*i)//i+1)
    return [i for i, ok in enumerate(sieve) if ok]


PRIMES = primes_upto(SIEVE)
BASE = {}
for prime in PRIMES[1:]:
    power = prime
    while power <= LIMIT:
        BASE[power] = prime
        power *= prime
POWERS = sorted(BASE)


def v2(n):
    return (n & -n).bit_length() - 1


def seed_factors(a):
    """Return known prime bases and pairwise coprime rough divisors."""
    seed = 2**a + 1
    rough = seed
    bases = []
    for p in PRIMES[1:]:
        if rough % p == 0:
            bases.append(p)
            while rough % p == 0:
                rough //= p
        if rough == 1:
            break
    blocks = [rough] if rough > 1 else []
    for d in range(1, a):
        if a % d or (a//d) % 2 == 0:
            continue
        refined = []
        for n in blocks:
            g = gcd(n, 2**d+1)
            q = n//g
            if g > 1 and q > 1 and gcd(g, q) == 1:
                refined.extend((g, q))
            else:
                refined.append(n)
        blocks = refined
    for hint in TABLE.get(a, ()):
        if hint < 2 or seed % hint:
            raise ArithmeticError("Invalid divisor hint")
        refined = []
        for n in blocks:
            g = gcd(hint, n)
            q = n//g
            if g > 1 and q > 1 and gcd(g, q) == 1:
                refined.extend((g, q))
            else:
                refined.append(n)
        blocks = refined
    large = []
    for n in blocks:
        if n < 2**64 and isprime(n):
            bases.append(n)
        else:
            large.append(n)
    return bases, large


@lru_cache(None)
def odd_factors(n):
    factors = []
    n >>= v2(n)
    for p in PRIMES[1:]:
        if p*p > n:
            break
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        factors.append(n)
    return tuple(factors)


def largest_bound(A, B, s):
    """Bound the largest component by deleting the least until only one remains."""
    D = B
    T = B//(A-B)
    for h in range(s, 1, -1):
        top = h*(T+1)-1
        T, D = D*(T+2), D*(top+1)
    return T


def tail(A, B, s, L, used, forced, blocks, valuation, stats, even_seed, ceiling=None):
    """Branch on a mandatory base without requiring it to be the first component."""
    # Exhaustion is reported as unresolved. It can never exclude a solution.
    if stats['tail_nodes'] > 120000:
        return True
    stats['tail_nodes'] += 1
    if A <= B or valuation < s:
        return False
    L = max(L, B//(A-B)+(s > 1))
    if s == 1:
        x, r = divmod(B, A-B)
        if r or x < L or x % 2 == 0 or (x.bit_length() <= 64 and not pp_base(x)):
            return False
        if any(x % p == 0 for p in used):
            return False
        return True
    if any(B % p == 0 for p in used):
        return False
    if s == 2:
        K = A-B
        lb = max(L, B//K+1)
        ub = 2*B//K
        H = (1 << ((valuation+1)//2))-1
        if K*H > B:
            ub = min(ub, B*(H+1)//(K*H-B))
        if ub-lb < 600:
            for x in range(lb | 1, ub+1, 2):
                y, rem = divmod(B*(x+1), K*x-B)
                if rem == 0 and y > x and y % 2 and gcd(x, y) == 1 and all((x*y) % p for p in used):
                    if all(z >= 2**64 or pp_base(z) for z in (x, y)):
                        return True
            return False
    required = {}
    remainder = B
    for p in forced:
        if p in used:
            continue
        z = 1
        while remainder % p == 0:
            z *= p
            remainder //= p
        required[p] = max(z, forced[p])
    # Discover further mandatory small bases directly in the reduced denominator.
    for p in PRIMES[1:55]:
        if remainder % p:
            continue
        z = 1
        while remainder % p == 0:
            z *= p
            remainder //= p
        required[p] = z
    free = s-len(required)
    if free < 0 or (free == 0 and remainder != 1):
        return False
    # Split the unassigned denominator into coprime factors using divisor hints.
    groups = [remainder] if remainder > 1 else []
    for hint in blocks:
        refined = []
        for n in groups:
            d = gcd(n, hint)
            q = n//d
            while (g := gcd(q, d)) > 1:
                d *= g
                q //= g
            refined.extend(v for v in (q, d) if v > 1)
        groups = refined
    if len(groups) > free:
        return False
    for n in groups[:]:
        if n >= 2**64:
            continue
        for p, e in small_factorization(n):
            required[p] = p**e
            free -= 1
        groups.remove(n)
    if len(groups) > free:
        return False
    if len(groups) == free:
        for n in groups:
            power = perfect_power(n, factor=False)
            p = int(power[0]) if power else n
            if not isprime(p):
                return False
            # There is only one available prime base per coprime group.
            # A surviving completion itself forces p to be prime.
            required[p] = n
        free = 0
        groups = []
    mandatory = []
    for p, z in required.items():
        while z < L:
            z *= p
        mandatory.append((p, z))
    if sum(v2(p+1) for p, z in mandatory)+free*valuation < valuation:
        return False
    mins = [z for p, z in mandatory]
    caps = [v2(p+1) for p, z in mandatory]
    for n in groups:
        root, exact = integer_nthroot(n, free-len(groups)+1)
        mins.append(max(L, int(root)+(not exact)))
        caps.append(1 if (even_seed.bit_length()-1) %
                    2 == 0 and even_seed % n == 0 else valuation)
    mins.extend([L]*(free-len(groups)))
    caps.extend([valuation]*(free-len(groups)))
    # If even_seed=2^a+1 with even a, every prime dividing it is 1 mod 4.
    if sum(caps) < valuation:
        return False
    for i in range(s):
        need = max(0, valuation-(sum(caps)-caps[i]))
        mins[i] = max(mins[i], (1 << need)-1)
    u, v = B, A
    for z in mins:
        u *= z+1
        v *= z
    if u < v:
        return False
    if not mandatory:
        return True
    # Prefer the prime for which the other slots cannot supply the full ratio.
    M = largest_bound(A, B, s)
    if ceiling is not None:
        M = min(M, ceiling)
    choice = None
    for i, (p, z) in enumerate(mandatory):
        w = mins[i]
        rest_u, rest_v = u//(w+1), v//w
        upper = min(M, rest_u//(rest_v-rest_u)) if rest_v > rest_u else M
        # Ordering heuristic only.
        score = (upper.bit_length()-z.bit_length())/p.bit_length()
        if choice is None or score < choice[0]:
            choice = (score, p, z, upper)
    _, p, z, upper = choice
    nxt = {q: w for q, w in required.items() if q != p}
    while z <= upper:
        U, V = A*z, B*(z+1)
        g = gcd(U, V)
        if U > V and tail(U//g, V//g, s-1, L, used | {p}, nxt, (*blocks, z+1), v2(U//g), stats, even_seed, M):
            return True
        z *= p
    return False


@lru_cache(20000)
def small_factorization(x):
    assert 1 < x < 2**64
    factors = tuple((int(p), int(e)) for p, e in factorint(x).items())
    assert prod(p**e for p, e in factors) == x and all(isprime(p)
                                                       for p, e in factors)
    return factors


@lru_cache(20000)
def pp_base(x):
    if not 1 < x < 2**64:
        raise ValueError(x)
    if isprime(x):
        return x
    fs = factorint(x)
    if len(fs) != 1:
        return 0
    (p, e), = fs.items()
    assert p**e == x and isprime(p)
    return int(p)


def screen(a, odd_slots=11):
    seed, blocks = seed_factors(a)
    stats = Counter()

    def search(A, B, s, lo, used, known):
        stats['nodes'] += 1
        if A <= B or v2(A) < s:
            return False
        e = 1 << a
        gap_num, gap_den = A*(e+1), B*e
        g = gcd(gap_num, gap_den)
        if cap(gap_num//g, gap_den//g, s, e, lo):
            return False
        forced = {}
        for p in known:
            if B % p == 0:
                if p in used:
                    return False
                e_power = p
                while B % (e_power*p) == 0:
                    e_power *= p
                forced[p] = e_power
        if 3 not in used:
            forced.setdefault(3, 3)
        free = s-len(forced)-len(blocks)
        if free < 0:
            return False
        if s == 1:
            x, rem = divmod(B, A-B)
            if rem or x < lo or x % 2 == 0:
                return False
            if x <= LIMIT and (x not in BASE or BASE[x] in used):
                return False
            return True
        lo = max(lo, B//(A-B)+1)
        hi = s*B//(A-B)
        if lo > hi:
            return False
        valuation = v2(A)
        divisor_limits = []
        for p in used:
            z = p
            while A % z == 0:
                z *= p
            divisor_limits.append(z)

        def allowed(z):
            return (v2(z+1) <= valuation-s+1 and
                    all((z+1) % d for d in divisor_limits))

        def possible(L):
            mins = []
            caps = []
            for p, z in forced.items():
                while z < L:
                    z *= p
                for _ in range(8):
                    if allowed(z):
                        break
                    z *= p
                mins.append(z)
                caps.append(v2(p+1))
            for block in blocks:
                root, exact = integer_nthroot(block, free+1)
                mins.append(max(SIEVE+1, L, int(root)+(not exact)))
                caps.append(1 if a % 2 == 0 else valuation)
            idx = bisect_left(POWERS, L)
            for _ in range(free):
                while idx < len(POWERS):
                    z = POWERS[idx]
                    idx += 1
                    if BASE[z] not in forced and BASE[z] not in used and allowed(z):
                        break
                else:
                    z = max(L, LIMIT+1)
                mins.append(z)
                caps.append(valuation)
            if sum(caps) < valuation:
                return False
            # Each slot must absorb all valuation the others cannot carry.
            for i in range(s):
                need = max(0, valuation-(sum(caps)-caps[i]))
                mins[i] = max(mins[i], 2**need-1)
            # At least one slot must absorb the average. Test every possible slot.
            avg = (valuation+s-1)//s
            u, v = B, A
            for z in mins:
                u *= z+1
                v *= z
            if u < v:
                return False
            for i, z in enumerate(mins):
                if caps[i] >= avg:
                    w = max(z, 2**avg-1)
                    if u*z*(w+1) >= v*(z+1)*w:
                        return True
            return False
        if not possible(lo):
            return False
        if hi > LIMIT and (free or blocks) and possible(max(lo, LIMIT+1)):
            threshold = max(lo, LIMIT+1)
            if tail(A, B, s, threshold, used, forced, blocks, valuation, stats, (1 << a)+1):
                stats['unresolved_tails'] += 1
                return True
        for i in range(bisect_left(POWERS, lo), bisect_left(POWERS, hi+1)):
            x = POWERS[i]
            p = BASE[x]
            if p in used or (p not in forced and free == 0) or x < forced.get(p, 1) or not allowed(x):
                continue
            U, V = A*x, B*(x+1)
            g = gcd(U, V)
            if search(U//g, V//g, s-1, x+1, used | {p}, known.union(odd_factors(x+1))):
                return True
        if hi > LIMIT and free == 0 and not blocks:
            for p, z in forced.items():
                while z < max(lo, LIMIT+1):
                    z *= p
                while z <= hi:
                    if allowed(z):
                        U, V = A*z, B*(z+1)
                        g = gcd(U, V)
                        if search(U//g, V//g, s-1, z+1, used | {p}, known):
                            return True
                    z *= p
        return False
    surviving = search(2**(a+1), 2**a+1, odd_slots, 3, set(), set(seed))
    return surviving, stats


def verify_all():
    from upper import exclude_high
    from wall_exponent import wall_solutions
    # Every known example survives when the relevant odd slot count is supplied.
    for exponent, count in [(1, 1), (2, 2), (1, 2), (6, 4), (18, 11)]:
        assert screen(exponent, count)[0]
    print("Unbounded range states:", exclude_high(), flush=True)
    survivors = []
    sorted_states = tail_states = 0
    for a in range(10, 768):
        possible, stats = screen(a)
        sorted_states += stats['nodes']
        tail_states += stats['tail_nodes']
        if possible:
            survivors.append(a)
    print("Sorted states:", sorted_states,
          "Tail states:", tail_states, flush=True)
    print("Surviving exponents:", survivors, flush=True)
    assert survivors == [18]
    states, solutions = wall_solutions()
    expected = (2**18, 3, 7, 11, 13, 19, 37, 79, 109, 157, 313, 625)
    assert solutions == [expected]
    assert prod(x+1 for x in expected) == 2*prod(expected)
    assert prod(expected) == 146361946186458562560000
    print("Fixed-exponent states:", states, "Unique product:", prod(expected))


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 1:
        verify_all()
    else:
        first, last = map(int, sys.argv[1:])
        for a in range(first, last+1):
            possible, stats = screen(a)
            print(a, 'unresolved' if possible else 'excluded',
                  dict(stats), flush=True)
