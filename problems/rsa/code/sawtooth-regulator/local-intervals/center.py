"""Certify a factor or a quadratic residue at a completed Pell midpoint.

The promise is N = r*s, with distinct odd primes r = 1, s = 3 modulo 4.
The public schedule needs only the limiting prime. Full periods can be huge.
"""

from math import gcd, isqrt


def primes_through(limit):
    if limit < 2:
        return []
    sieve = bytearray(b'\1') * (limit + 1)
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            start = prime * prime
            sieve[start::prime] = bytes(1 + (limit - start) // prime)
    return [n for n in range(2, limit + 1) if sieve[n]]


def schedule(limit):
    """Yield (prime whose character is constrained, helper, multiplier)."""
    helpers = []
    for prime in primes_through(limit):
        if prime == 2 or prime % 4 == 3:
            helpers.append(prime)
            yield prime, None, prime
        else:
            helper = next(t for t in helpers if pow(t, (prime - 1) // 2, prime) == prime - 1)
            yield prime, helper, prime * helper


def center(n, m, budget=None):
    """Stop at the first nonidentity reflection. Report budget exhaustion separately."""
    if n <= 1 or n % 4 != 3 or not 1 < m < n:
        raise ValueError('require a semiprime N = 3 mod 4 and 1 < m < N')
    common = gcd(n, m)
    if common > 1:
        return {'status': 'divisor in multiplier', 'divisor': common, 'steps': 0}
    d = m * n
    root = isqrt(d)
    p, q, steps = 0, 1, 0
    while budget is None or steps < budget:
        digit = (p + root) // q
        p = digit * q - p
        q = (d - p * p) // q
        steps += 1
        if q > 1 and 2 * p % q == 0:
            common = gcd(q, n)
            assert q * q < d and d % q == 0, (n, m, p, q)
            return {'status': 'split' if common > 1 else 'trivial center', 'divisor': common,
                    'central_norm': q, 'central_sign': 1 if steps % 2 == 0 else -1,
                    'central_p': p, 'steps': steps}
        if q == 1:
            raise ArithmeticError('the specified fields must have a nonidentity even center')
    return {'status': 'budget exhausted', 'steps': steps, 'final_p': p, 'final_q': q}


def search(n, limit, budget=None):
    """A paired character conclusion uses a completed auxiliary result when needed."""
    residues, history = set(), []
    for prime, helper, multiplier in schedule(limit):
        if multiplier >= n:
            raise ValueError('the multiplier must be smaller than N')
        result = center(n, multiplier, budget)
        row = dict(prime=prime, helper=helper, multiplier=multiplier, **result)
        history.append(row)
        if result.get('divisor', 1) > 1:
            factor = result['divisor']
            assert 1 < factor < n and n % factor == 0
            return dict(factors=[factor, n // factor], residues=sorted(residues), history=history)
        if result['status'] == 'trivial center':
            norm = result['central_norm']
            if norm == prime or (helper in residues and norm == multiplier):
                residues.add(prime)
            else:
                # A helper-only norm is excluded, even when the helper run timed out.
                assert helper is not None and norm == multiplier
    return dict(factors=[], residues=sorted(residues), history=history)
