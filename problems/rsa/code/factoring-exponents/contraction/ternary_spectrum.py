"""Exact checks for the three-bit crossing in the Rudich–Rousseau network.

The prefix experiment constructs a small multiplication table explicitly. It demonstrates
the algebraic reduction, not a fast factorization algorithm. Python 3.10+ standard library.
"""

from itertools import combinations_with_replacement, product
from math import comb
from random import Random


def sign(x, y):
    x0, x1, x2 = (x >> j & 1 for j in range(3))
    y0, y1, y2 = (y >> j & 1 for j in range(3))
    parity = (x0*y0 + x0*y1 + x0*y2 + x1*y1 + x1*y2 + x2*y2
              + y0*x1*x2 + x0*y1*x2 + x0*x1*y2) & 1
    return -1 if parity else 1


def block(x, y, u, v):
    r = sign(x, y)*sign(v, u) if x^y == v^u else 0
    c = sign(x, u)*sign(v, y) if x^u == v^y else 0
    return r, c


def wave(x, y, freq):
    return sign(x, y) * (-1 if (y & freq).bit_count() & 1 else 1)


def mul_linear(coeffs, r, c):
    output = [0] * (len(coeffs)+1)
    for i, z in enumerate(coeffs):
        output[i] += z*r
        output[i+1] += z*c
    return output


def parts(t, x, y, u, v):
    coeffs = [1]
    for j in range(t):
        r, c = block(*((n >> (3*j)) & 7 for n in (x, y, u, v)))
        coeffs = mul_linear(coeffs, r, c)
    return coeffs


def rational_rank(t, i):
    return sum(comb(t,j)*8**(t-j)*56**j for j in range(i+1))


def mode_count(t, i):
    return comb(t,i)*8**(t-i)*56**i


def eigenvalue(t, i, j):
    if j > i:
        return 0
    return comb(t-j, i-j)*8**(t-i)*(-6)**(i-j)*2**j


def pop_blocks(n):
    count = 0
    while n:
        count += (n & 7) != 0
        n >>= 3
    return count


def tensor_sign(t, x, y):
    result = 1
    for j in range(t):
        result *= sign((x >> (3*j)) & 7, (y >> (3*j)) & 7)
    return result


def walsh(values, modulus):
    transformed = values[:]
    stride = 1
    while stride < len(transformed):
        for start in range(0, len(transformed), 2*stride):
            for lo in range(start, start+stride):
                hi = lo+stride
                a, b = transformed[lo], transformed[hi]
                transformed[lo] = (a+b) % modulus
                transformed[hi] = (a-b) % modulus
        stride *= 2
    return transformed


def signed_transform(t, f, modulus=3):
    """Store modes by XOR key k, then concatenate the three-bit frequencies into one number."""
    size = 8**t
    return [walsh([tensor_sign(t,k^y,y)*f(k^y,y) for y in range(size)], modulus)
            for k in range(size)]


def direct_rank_mod(matrix, prime):
    """Finite-field row reduction, independent of the spectral formulas."""
    rows = [[x % prime for x in row] for row in matrix]
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], -1, prime)
        for j in range(rank+1, len(rows)):
            if rows[j][col]:
                factor = rows[j][col]*inv % prime
                rows[j][col:] = [(a - factor*b) % prime for a,b in zip(rows[j][col:], rows[rank][col:])]
        rank += 1
    return rank


def check_blocks():
    for x,y,u,v in product(range(8), repeat=4):
        r,c = block(x,y,u,v)
        assert r+c == 2*int(x==v and y==u)
        modes = [wave(x,y,h)*wave(v,u,h)*int(x^y==v^u) for h in range(8)]
        assert (modes[0]-r)%3 == 0 and (sum(modes[1:])-c)%3 == 0
    print("All 4,096 single-block entries matched both ternary factors.")
    rng = Random(20261128)
    for t in (1,2,3):
        size = 8**t
        for _ in range(50):
            x,y,u = [rng.randrange(size) for _ in range(3)]
            v = x^y^u
            direct = parts(t,x,y,u,v)
            counts = [0]*(t+1)
            for h in range(size):
                product_sign = tensor_sign(t,x,y)*tensor_sign(t,v,u)
                product_sign *= -1 if ((y^u)&h).bit_count() & 1 else 1
                counts[pop_blocks(h)] += product_sign
            assert [v%3 for v in counts] == [v%3 for v in direct]
            # At odd moduli, one can reconstruct the literal integer entries modulo m
            # from the eigenvalues and signed Walsh modes via division by 8^t.
            for m in (5, 9, 27):
                inv = pow(size,-1,m)
                assert all(sum(eigenvalue(t,i,j)*counts[j] for j in range(t+1))*inv % m
                           == direct[i]%m for i in range(t+1))
    print("150 multi-block tests matched the signed basis modulo 3, 5, 9 and 27.")


def check_ranks():
    t = 2
    size = 8**t
    totals = [0]*(t+1)
    # Every one of the 64 XOR fibers is tested, giving ranks for the full 4096 by
    # 4096 matrix with no cross-fiber entries. No equal-fiber shortcut is used here.
    for key in range(size):
        matrix = [[parts(t,key^y,y,u,key^u) for u in range(size)] for y in range(size)]
        for i in range(t+1):
            totals[i] += direct_rank_mod([[entry[i] for entry in row] for row in matrix],3)
    assert totals == [mode_count(t,i) for i in range(t+1)] == [64,896,3136]
    print("Independent row reduction of all 64 fibers gave full six-bit ranks", totals)
    for t in range(1,51):
        assert sum(mode_count(t,i) for i in range(t+1)) == 64**t
        for i in range(t+1):
            assert mode_count(t,i)*mode_count(t,t-i) == 448**t * comb(t,i)**2
            assert mode_count(t,i)*mode_count(t,t-i) <= 1792**t
            assert rational_rank(t,i)*rational_rank(t,t-i) <= 1792**t
            for a in (1,2,3):
                for j in range(i+1):
                    if i-j >= a:
                        assert eigenvalue(t,i,j) % 3**a == 0
    print("Dimension, ternary and rational rank-product bounds, and 3-adic support checked through 50 blocks.")


def check_mixtures():
    # The central-layer lower bound also covers overlapping field-linear combinations.
    # On one fixed XOR fiber, test both cuts of every element of the two-block span.
    def components(x,y,u,v):
        a,b = block(*(z & 7 for z in (x,y,u,v)))
        c,d = block(*(z >> 3 for z in (x,y,u,v)))
        return a*c, b*c, a*d, b*d

    key = 19
    row_ranks = {}
    for column_cut in (False, True):
        tensors = [[components(key^y, u, y, key^u) if column_cut
                    else components(key^y, y, u, key^u) for u in range(64)] for y in range(64)]
        for coefficients in product(range(3), repeat=4):
            matrix = [[sum(c*v for c,v in zip(coefficients, entry)) for entry in row]
                      for row in tensors]
            expected = sum(7**(2-m.bit_count() if column_cut else m.bit_count())
                           for m,c in enumerate(coefficients) if c)
            assert direct_rank_mod(matrix, 3) == expected
            if not column_cut:
                row_ranks[coefficients] = expected
            else:
                weights = [m.bit_count() for m,c in enumerate(coefficients) if c]
                product_rank = expected*row_ranks[coefficients]
                assert product_rank >= 7**2 * len(weights)**2
                assert (product_rank == 7**2 * len(weights)**2) == (len(set(weights)) <= 1)
    print("Both ranks matched for all 81 ternary linear combinations on a six-bit XOR fiber.")


def check_batches():
    def profile(t, m):
        batch = (2**t + m-1)//m
        layer_sizes = [comb(t,i) for i in range(t+1)]
        parts = sum((size+batch-1)//batch for size in layer_sizes)
        assert parts <= t+m
        max_batch = min(batch,max(layer_sizes))
        largest_product = max((8**t*7**i*min(batch,size)) *
                              (8**t*7**(t-i)*min(batch,size))
                              for i,size in enumerate(layer_sizes))
        assert largest_product == 448**t*max_batch**2
        return batch,parts,max(layer_sizes)
    for t in range(61):
        for m in sorted({1, t+1, max(1,2*t), 2**(t//2), 2**t}):
            profile(t,m)
    size,parts,old = profile(20,21)
    assert (size,parts,old) == (49933,36,184756)
    print(f"20 blocks: 21 layers become {parts} batches. Largest rank product falls by {(old/size)**2:.8f}x.")


def check_prefix_driver():
    # Six-bit label domain. This is one crossing with a multiplication constraint
    # on its bottom side. The two sides are contracted in signed Walsh coordinates.
    t = 2
    size = 8**t
    width = 6
    cache = {}
    prime_list = [p for p in range(2,size) if all(p % d for d in range(2,p))]
    cases = [(p,q) for p,q in combinations_with_replacement(prime_list,2) if p*q < size]
    for p,q in cases:
        n = p*q
        bottom = signed_transform(t, lambda v,u: int(v*u == n))
        prefix = 0
        for bit in reversed(range(width)):
            child = 2*prefix
            if (bit,child) not in cache:
                cache[bit,child] = signed_transform(t, lambda x,y: int(x >> bit == child))
            top = cache[bit,child]
            sums = [0]*(t+1)
            for k in range(size):
                for h in range(size):
                    sums[pop_blocks(h)] += top[k][h]*bottom[k][h]
            raw = sum(sums)*pow(2**t,-1,3) % 3
            expected = sum(1 for d in range(1,n+1) if n%d==0 and d >> bit == child)
            assert raw == expected%3
            proper = (raw - int(1 >> bit == child) - int(n >> bit == child))%3
            assert 0 <= proper <= 2 and proper == sum(d >> bit == child for d in {p,q})
            prefix = child if proper else child+1
        assert prefix == min(p,q)
    print(f"Recovered the least factor for all {len(cases)} six-bit-or-shorter semiprimes,"
          f" including squares, using {len(cases)*width} tensor prefix decisions.")


if __name__ == "__main__":
    check_blocks()
    check_ranks()
    check_mixtures()
    check_batches()
    check_prefix_driver()
