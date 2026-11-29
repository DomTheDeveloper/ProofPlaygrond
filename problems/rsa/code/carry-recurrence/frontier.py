"""Exact Euclidean count of a high-digit rectangle over one low modular pair."""


def floor_sum(length, modulus, a, b):
    """Sum floor((a*i+b)/modulus), i=0,...,length-1. Signed a,b are allowed."""
    if length < 0 or modulus < 1:
        raise ValueError("invalid length or modulus")
    total = 0
    while True:
        whole_a, a = divmod(a, modulus)
        whole_b, b = divmod(b, modulus)
        total += whole_a * length * (length - 1) // 2 + whole_b * length
        top = a * length + b
        if top < modulus:
            return total
        length, b = divmod(top, modulus)
        modulus, a = a, modulus


def line(n, k, u):
    """Return v, slope, intercept for the next k-bit chunks after low digit u."""
    m = 1 << k
    if k < 1 or n % 2 == 0 or not 0 < u < m or u % 2 == 0:
        raise ValueError("use an odd modulus target and odd low factor digit")
    inv = pow(u, -1, m)
    v = n * inv % m
    c = (n - u * v) // m
    return v, -v * inv % m, c * inv % m


def rectangle(n, k, u, xlo, xhi, ylo, yhi):
    """Number of high digit pairs in half-open bounds giving the product modulo 2^(2k)."""
    m = 1 << k
    if not (0 <= xlo <= xhi <= m and 0 <= ylo <= yhi <= m):
        raise ValueError("rectangle outside the high-digit square")
    _, a, b = line(n, k, u)
    b += a * xlo
    return floor_sum(xhi - xlo, m, a, b - ylo) - floor_sum(xhi - xlo, m, a, b - yhi)
