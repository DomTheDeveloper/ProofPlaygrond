"""The fixed −3 observation for the prime-pair atlas."""
from math import gcd, isqrt

from .minus3 import factor_from_reps, norm_arcs, sixth_root, split_certificate


DEFAULT_BLOCK_LIMIT = 256


def prime_pair_label(residues):
    """These conclusions require N to be a product of distinct primes greater than 3."""
    return {
        "prime_residues_mod_3": sorted(residues),
        "sum_mod_3": sum(residues) % 3,
        "minus3_is_square": all(r == 1 for r in residues),
    }


def measure(n, small_divisors=(), *, max_blocks=DEFAULT_BLOCK_LIMIT, multiplicity=None):
    """Inspect a prefix of the norm sector, or its entirety when max_blocks is None."""
    if max_blocks is not None and (type(max_blocks) is not int or max_blocks < 0):
        raise ValueError("minus3_blocks must be a nonnegative integer or None")
    if multiplicity is not None and (type(multiplicity) is not int or multiplicity < 1):
        raise ValueError("minus3_multiplicity must be a positive integer or None")
    result = {
        "status": "outside_domain", "evidence": None, "under_semiprime_promise": None,
        "representations": [], "factor_pair": None, "sqrt_minus3_mod_N": None,
        "search": {"method": "tangent_lines" if multiplicity is None else "lattice",
                   "multiplicity": multiplicity, "block_limit": max_blocks,
                   "total_blocks": None, "visited_blocks": 0, "complete": False},
    }
    if n < 35 or gcd(n, 6) != 1 or isqrt(n)**2 == n:
        result["evidence"] = "size, factor 2 or 3, or perfect square excludes the promise"
        return result
    if (len(small_divisors) >= 2 and small_divisors[0]*small_divisors[1] != n
            or any(n % (d*d) == 0 for d in small_divisors)):
        result["evidence"] = "known divisors exclude a product of two distinct primes"
        return result
    if n % 3 == 2:
        result.update(status="decided", evidence="product modulo 3",
                      under_semiprime_promise=prime_pair_label((1, 2)))
        return result

    scan = result["search"]
    if multiplicity is None:
        width = sixth_root(n)
        points, visited, lines = norm_arcs(n, all_reps=True, max_blocks=max_blocks)
        scan["candidate_lines"] = lines
    else:
        from .eisenstein_blocks import block_width, search
        width = block_width(n, multiplicity)
        points, counts = search(n, multiplicity, max_blocks=max_blocks)
        visited = counts.planned_blocks
        scan["lll_calls"] = counts.lll_calls
    total = (isqrt(n // 3) + width - 1) // width
    scan.update(total_blocks=total, visited_blocks=visited, complete=(visited == total))
    result["representations"] = points

    if points:
        a, b = points[0]
        if any(gcd(y, n) != 1 for _, y in points):
            result["evidence"] = "a nonprimitive norm representation excludes squarefreeness"
            return result
        root = (2*a + b) * pow(b, -1, n) % n
        if (root*root + 3) % n:
            raise ArithmeticError("invalid square-root witness")
        result["sqrt_minus3_mod_N"] = root
        if len(points) > 2 or (scan["complete"] and len(points) != 2):
            result["evidence"] = "representation count excludes the semiprime promise"
            return result
        if len(points) == 2:
            pair = factor_from_reps(n, points)
            if pair is None:
                result["evidence"] = "the two norm points exclude the semiprime promise"
                return result
            result["factor_pair"] = pair
        result.update(status="decided", evidence="two norm representations" if len(points) == 2
                      else "one primitive norm representation",
                      under_semiprime_promise=prime_pair_label((1, 1)))
    elif scan["complete"]:
        result.update(status="decided", evidence="empty complete norm sector",
                      under_semiprime_promise=prime_pair_label((2, 2)))
    elif small_divisors:
        d = small_divisors[0]
        pair = tuple(sorted((d, n // d)))
        result.update(status="decided", evidence="existing atlas divisor", factor_pair=pair,
                      under_semiprime_promise=prime_pair_label((d % 3, (n // d) % 3)))
    else:
        z = split_certificate(n)
        if z is None:
            result.update(status="unknown", evidence="incomplete norm sector")
            return result
        result["cube_root_of_unity"] = z
        d = gcd(z-1, n)
        if d == 1:
            root = (2*z + 1) % n
            if (root*root + 3) % n:
                raise ArithmeticError("invalid cube-root witness")
            result["sqrt_minus3_mod_N"] = root
        else:
            result["factor_pair"] = tuple(sorted((d, n // d)))
        result.update(status="decided", evidence="nonidentity cube root of unity",
                      under_semiprime_promise=prime_pair_label((1, 1)))
    return result
