"""Exact equality-partition comparison on coordinate vectors modulo two hidden primes."""
from math import gcd
from collision_sieve import solve, unique_indices


def solve_vectors(n, rows):
    """Assumes n=pq for distinct primes. Checks whether a pair agrees in just one prime field."""
    if n < 2:
        raise ValueError("expected a modulus >= 2")
    entries = unique_indices(tuple(x % n for x in row) for row in rows)
    points = [row for _,row in entries]
    size = len(points[0]) if points else 0
    if any(len(row) != size for row in points):
        raise ValueError("all vectors must have the same dimension")
    for coordinate in range(size or 0):
        scalar = solve(n, [a[coordinate] for a in points])
        if scalar['status'] != 'factor':
            continue
        p,q = scalar['factor'],scalar['cofactor']
        for prime in (p,q):
            ordered = sorted((tuple(x % prime for x in row),j) for j,row in enumerate(points))
            for (left, i), (right, j) in zip(ordered, ordered[1:]):
                if left == right:
                    h = gcd(n, *(x-y for x,y in zip(points[i],points[j])))
                    if h != prime:
                        raise ArithmeticError("tuple collision failed full-coordinate validation")
                    return dict(status='vector_pair',factor=prime,cofactor=n//prime,
                                pair=[entries[i][0],entries[j][0]],projected_coordinate=coordinate)
        return dict(status='no_vector_pair',incidental_scalar_factor=p, projected_coordinate=coordinate)
    return dict(status='no_vector_pair')
