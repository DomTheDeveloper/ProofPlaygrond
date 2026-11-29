"""Construct a balanced patch and count its contacts directly from its sites."""
from collections import Counter
from itertools import product
from math import isqrt


def patch(n):
    if n < 1:
        raise ValueError("n must be positive")
    if n == 1:
        return {(0, 0, 0), (0, 0, 1)}
    r = 1 + isqrt(3 * n - 1)
    a, b, c = r // 3, (r + 1) // 3, (r + 2) // 3
    sites = {(i, j, side) for i, j, side in product(range(a+b), range(b+c), range(2))
             if b <= i + j + side < b + a + c}
    for k in range(r*r // 3 - n):
        if k < b:
            cut = (k, b-1-k, 1), (k, b-k, 0)
        else:
            h = k - b
            cut = (h, b-h, 1), (h, b+1-h, 0)
        for site in cut:
            sites.remove(site)
    return sites


def neighbors(site):
    i, j, side = site
    step = 1 if side else -1
    return (i, j, 1-side), (i+step, j, 1-side), (i, j+step, 1-side)


def profile(n):
    sites = patch(n)
    degrees = Counter(sum(v in sites for v in neighbors(u)) for u in sites)
    contacts = sum(k * count for k, count in degrees.items()) // 2
    boundary = sum((3-k) * count for k, count in degrees.items())
    r = 1 + isqrt(3*n - 1)
    assert (len(sites), contacts, boundary) == (2*n, 3*n-r, 2*r)
    return contacts, boundary, dict(sorted(degrees.items()))


if __name__ == "__main__":
    for n in (1, 2, 3, 4, 5, 7, 10, 12, 17, 22):
        print(f"n={n}: contacts, boundary, internal degrees =", profile(n))
