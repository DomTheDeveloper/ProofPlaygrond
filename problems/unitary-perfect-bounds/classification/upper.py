"""Rule out every 2-adic exponent at least 768 simultaneously."""
from math import gcd, isqrt


def cap(a, b, odd_slots, threshold, lower):
    """Can the sorted components still include an even power at least threshold? Return True if impossible."""
    count = odd_slots + 1
    k = a - b
    upper = count * b // k
    if upper >= threshold:
        return False
    least = max(lower, b // k + 1) | 1
    if least > upper:
        return True
    inverse = b * (least + 1) // (k * least - b)
    denominator = b * (upper + 1)
    for count in range(count - 1, 0, -1):
        upper = count * (inverse + 1) - 1
        if upper >= threshold:
            return False
        if upper < least:
            return True
        inverse, denominator = denominator * \
            (inverse + 2), denominator * (upper + 1)
    return True


def prime_base(x):
    """Return the base if x is a prime power, otherwise zero. All inputs are small."""
    for p in range(2, isqrt(x) + 1):
        if x % p == 0:
            while x % p == 0:
                x //= p
            return p if x == 1 else 0
    return x


def exclude_high(cutoff=768):
    nodes = 0

    def visit(a, b, slots, lower, used, spent):
        nonlocal nodes
        nodes += 1
        exponent = max(cutoff, spent + slots - 1, (b // (a - b)).bit_length())
        even = 1 << exponent
        if cap(a, b, slots, even, lower):
            return
        if slots == 1:
            k = a - b
            while k * even <= a*b + b:
                x, rem = divmod(b * (even + 1), k * even - b)
                if not rem and x >= lower and x % 2 and prime_base(x) not in used | {0}:
                    raise ArithmeticError("Possible final pair", x, even)
                even *= 2
            return
        forced = {p for p in (3, 5, 7, 11, 13, 17, 19,
                              23, 29, 31) if b % p == 0}
        if forced & used:
            return
        if 3 not in used:
            forced.add(3)
        if len(forced) > slots:
            return
        forced_powers = {}
        for p in forced:
            z = p
            while b % (z * p) == 0:
                z *= p
            forced_powers[p] = z
        forbidden = []
        for p in used:
            z = p
            while a % z == 0:
                z *= p
            forbidden.append(z)

        def possible(lb):
            bounds = []
            for p, z in forced_powers.items():
                while z < lb:
                    z *= p
                bounds.append(z)
            z = lb | 1
            for _ in range(slots - len(forced)):
                while z < lb + 120 and (any((z+1) % d == 0 for d in forbidden)
                                        or (z <= 20000 and prime_base(z) in used | forced | {0})):
                    z += 2
                bounds.append(z)
                z += 2
            need = (exponent + 1 - spent + slots - 1) // slots
            i = bounds.index(max(bounds))
            bounds[i] = max(bounds[i], (1 << need) - 1)
            u, v = b * (even + 1), a * even
            for z in bounds:
                u *= z + 1
                v *= z
            return u >= v

        lower = max(lower, b // (a - b) + 1)
        upper = slots * b * (even + 1) // ((a - b) * even - b)
        if lower > upper or not possible(lower):
            return
        left, right = lower, upper
        while left <= right:
            mid = (left + right) // 2
            if possible(mid):
                left = mid + 1
            else:
                right = mid - 1
        for x in range(lower | 1, right + 1, 2):
            p = prime_base(x)
            if not p or p in used or x < forced_powers.get(p, 1):
                continue
            if any((x+1) % d == 0 for d in forbidden):
                continue
            u, v = a*x, b*(x+1)
            g = gcd(u, v)
            valuation = ((x+1) & -(x+1)).bit_length() - 1
            visit(u//g, v//g, slots-1, x+1, used | {p}, spent+valuation)

    visit(2, 1, 11, 3, set(), 0)
    return nodes


if __name__ == "__main__":
    print("Excluded all exponents >= 768. States:", exclude_high())
