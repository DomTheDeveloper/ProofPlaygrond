"""Shanks' square forms factorization (SQUFOF).

A different equation from the half-sum Fermat search. Instead of scanning for a
single `a` with `a**2 - N` a perfect square, SQUFOF walks the principal cycle of
binary quadratic forms of discriminant `k*N` (the continued fraction of
`sqrt(k*N)`), looking for a *square form* `Q = r**2`. From that square form a
reverse walk reaches the cycle's symmetry point, where `gcd(N, Q)` is a proper
divisor. It is `O(N**(1/4))` with tiny constants and pure integer arithmetic --
the method of choice for medium (up to ~2**70) inputs, balanced or not, where
Fermat's one-step trick does not apply and Pollard rho is slower.

Ported from the canonical 64-bit reference (Wikipedia / Gower-Wagstaff 2008)
with exact `isqrt` arithmetic instead of floating point, a multiplier race, and
an explicit iteration budget so it can sit in a dispatcher ladder without
running away on inputs too large for its `N**(1/4)` cost.
"""
from math import gcd, isqrt

# Gower-Wagstaff racing multipliers (square-free products of 3,5,7,11).
MULTIPLIERS = (1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155)


def _mask(m):
    v = 0
    for x in range(m):
        v |= 1 << (x * x % m)
    return v


# Cheap residue pre-filter so the hot forward loop skips a full isqrt on the
# ~93% of forms that are obvious non-squares modulo 64, 63, 65 and 11.
_M64, _M63, _M65, _M11 = _mask(64), _mask(63), _mask(65), _mask(11)


def _isqrt_exact(n):
    if (_M64 >> (n & 63) & 1) == 0:
        return None
    if (_M63 >> (n % 63) & 1) == 0:
        return None
    if (_M65 >> (n % 65) & 1) == 0:
        return None
    if (_M11 >> (n % 11) & 1) == 0:
        return None
    r = isqrt(n)
    return r if r * r == n else None


def squfof(n, *, multipliers=MULTIPLIERS, max_iters=1 << 20):
    """Return (factor, stats); factor is a proper divisor of n or None.

    ``max_iters`` caps the total forward-phase steps summed over all multipliers,
    bounding the ``O(N**(1/4))`` work on inputs where it would be too slow.
    """
    stats = {"method": "squfof", "forward_steps": 0, "multipliers_tried": 0,
             "square_forms": 0, "winning_multiplier": None}
    if n < 2:
        return None, stats
    if n % 2 == 0:
        return 2, stats
    root = isqrt(n)
    if root * root == n:
        stats["square_forms"] += 1
        return root, stats
    s0 = root  # floor(sqrt(N)); the iteration bound is based on sqrt(N)
    budget = max_iters
    for k in multipliers:
        stats["multipliers_tried"] += 1
        d = k * n
        p0 = isqrt(d)
        if p0 * p0 == d:                       # k*N a perfect square
            g = gcd(p0, n)
            if 1 < g < n:
                stats["winning_multiplier"] = k
                return g, stats
            continue
        q_prev = 1
        p = p0
        q = d - p0 * p0
        if q == 0:
            continue
        bound = 3 * (2 * isqrt(2 * s0))        # B = 3 * L, L = 2*floor(sqrt(2*floor(sqrt N)))
        r = None
        i = 2
        limit = min(bound, i + budget)
        while i < limit:
            b = (p0 + p) // q
            p_prev = p
            p = b * q - p                      # P_{i+1} = b*Q_i - P_i
            q_next = q_prev + b * (p_prev - p)  # Q_{i+1} = Q_{i-1} + b*(P_i - P_{i+1})
            q_prev = q
            q = q_next
            stats["forward_steps"] += 1
            budget -= 1
            if not (i & 1):                    # even index: candidate square form
                rr = _isqrt_exact(q)
                if rr is not None:
                    r = rr
                    stats["square_forms"] += 1
                    break
            i += 1
        if r is None:
            if budget <= 0:
                stats["exhausted"] = True
                return None, stats
            continue
        # Reverse phase: start from the square form and walk to the symmetry point.
        b = (p0 - p) // r
        p = p_prev = b * r + p
        q_prev = r
        q = (d - p * p) // q_prev
        steps = 0
        max_reverse = bound + 2
        while steps < max_reverse:
            b = (p0 + p) // q
            p_prev = p
            p = b * q - p
            q_next = q_prev + b * (p_prev - p)
            q_prev = q
            q = q_next
            steps += 1
            if p == p_prev:                    # symmetry point
                break
        g = gcd(n, q_prev)
        if 1 < g < n:
            stats["winning_multiplier"] = k
            return g, stats
        if budget <= 0:
            stats["exhausted"] = True
            return None, stats
    return None, stats
