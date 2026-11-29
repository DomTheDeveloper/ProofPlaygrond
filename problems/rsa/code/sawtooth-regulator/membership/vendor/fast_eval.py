"""Enclose h_K R_K from a promised positive fundamental discriminant."""
import argparse
import ctypes
import weakref
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path
from time import perf_counter



def ceil_root(n, k):
    lo, hi = 0, 1 << ((n.bit_length() + k - 1) // k)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**k >= n:
            hi = m
        else:
            lo = m
    return hi


def plan(D, accuracy):
    """Plan by integer arithmetic alone. The three error allowances are independent."""
    if D <= 1 or not (D % 4 == 1 or (D % 4 == 0 and (D // 4) % 4 in (2, 3))):
        raise ValueError('expected the discriminant of a nontrivial real quadratic field')
    if isqrt(D)**2 == D:
        raise ValueError('square discriminants are excluded')
    if accuracy < 0:
        raise ValueError('accuracy must be nonnegative')
    root = isqrt(D) + 1
    z = 1
    # ln(2) < 0.693148. The denominator below bounds 2 sqrt(pi) z^(3/2) from below.
    while (2*z*isqrt(z) << (1000000*z // 693148)) < (root << (accuracy+3)):
        z += 1
    # pi > 3.14159, so pi M^2 / D > z.
    M = isqrt((100000*D*z)//314159) + 1
    weight = (4 * root * (1 + M.bit_length())) << (accuracy+3)
    order = max(5, (weight.bit_length()+2)//3)
    shrink = ceil_root(weight, order)
    return M, order-1, shrink


def kronecker(D, n):
    """Kronecker symbol for positive n; the evaluator needs no factorization."""
    value = 1
    while n % 2 == 0:
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            value = -value
        n //= 2
    a = D % n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                value = -value
        if a % 4 == n % 4 == 3:
            value = -value
        a, n = n % a, a
    return value if n == 1 else 0


def get_moment_function(D, force_python, sieve_limit=0):
    lib = Path(__file__).with_name('moments.so')
    if lib.is_file() and not force_python:
        library = ctypes.CDLL(str(lib))
        handle = str(D).encode()
        # Older compiled backends retain their original ABI.
        sieved = sieve_limit > 0 and hasattr(library, 'lval_sieve_new')
        if sieved:
            create = library.lval_sieve_new
            create.argtypes = [ctypes.c_char_p, ctypes.c_ulong]
            create.restype = ctypes.c_void_p
            release = library.lval_sieve_free
            release.argtypes, release.restype = [ctypes.c_void_p], None
            state = create(handle, min(sieve_limit, 1 << 27))
            sieved = bool(state)
        if sieved:
            handle, fn, handle_type = state, library.lval_sieved_moments, ctypes.c_void_p
        else:
            fn, handle_type = library.lval_moments, ctypes.c_char_p
        fn.argtypes = [handle_type, ctypes.c_ulong, ctypes.c_ulong, ctypes.c_uint,
                       ctypes.c_char_p, ctypes.c_size_t]
        fn.restype = ctypes.c_int
        max_ulong = (1 << (8*ctypes.sizeof(ctypes.c_ulong))) - 1
        def native(a, b, degree):
            if b > max_ulong:
                return portable(a,b,degree)
            # Each moment is at most width^(degree+1). One byte per bit is ample.
            width = b-a
            size = (degree+1)*((degree+1)*width.bit_length()+4)+1
            buf = ctypes.create_string_buffer(size)
            code = fn(handle, a, b, degree, buf, size)
            if code:
                raise RuntimeError(f'native moment calculation failed with code {code}')
            return tuple(map(int, buf.value.split()))
        if sieved:
            weakref.finalize(native, release, state)
    else:
        native = None

    def portable(a,b,degree):
        totals = [0]*(degree+1)
        for n in range(a,b):
            sign = kronecker(D,n)
            if sign:
                power = sign
                for j in range(degree+1):
                    totals[j] += power
                    power *= n-a
        return totals
    return (native, 'GMP+sieve' if sieved else 'GMP') if native else (portable, 'Python')


@lru_cache(None)
def lagrange_numerators(degree):
    rows = []
    for j in range(degree+1):
        coeffs = [1]
        for m in range(degree+1):
            if m == j:
                continue
            product = [0]*(len(coeffs)+1)
            for k,c in enumerate(coeffs):
                product[k] -= m*c
                product[k+1] += c
            coeffs = product
        mult = (-1)**(degree-j) * comb(degree,j)
        rows.append(tuple(mult*c for c in coeffs))
    return rows


def enclose(D, accuracy=0, *, direct=False, force_python=False, max_terms=10_000_000, use_sieve=True):
    M, degree, shrink = plan(D, accuracy)
    if M > max_terms:
        raise ValueError(f'planned endpoint {M} exceeds --max-terms {max_terms}; use --plan for its size')
    from kernel import Kernel
    scale = accuracy + D.bit_length()//2 + 40 + 2*degree
    precision = scale + D.bit_length() + 32
    moments, backend = get_moment_function(D, force_python, min((M+1)//2, 1 << 26) if use_sieve and not direct else 0)
    lower = upper = calls = blocks = 0
    rows = lagrange_numerators(degree)
    started = perf_counter()
    with Kernel(D, precision, scale) as kernel:
        # Adjacent blocks often share an endpoint.
        @lru_cache(maxsize=2)
        def bounds(n):
            nonlocal calls
            calls += 1
            return kernel.bounds(n)
        a = 1
        while a <= M:
            step = 0 if direct else min(a//(4*shrink*degree), (M+1-a)//degree)
            if step <= 1:
                count = 1 if step == 0 else degree
                for n in range(a, a+count):
                    sign = kronecker(D,n)
                    if sign:
                        lo,hi = bounds(n)
                        lower += lo if sign == 1 else -hi
                        upper += hi if sign == 1 else -lo
                a += count
                continue
            width = step * degree
            monomials = moments(a, a+width, degree)
            scaled = [v*step**(degree-k) for k,v in enumerate(monomials)]
            denom = factorial(degree) * step**degree
            block_lo = block_hi = 0
            for j,row in enumerate(rows):
                w = sum(c*v for c,v in zip(row,scaled))
                if not w:
                    continue
                lo,hi = bounds(a+j*step)
                block_lo += w * (lo if w>0 else hi)
                block_hi += w * (hi if w>0 else lo)
            lower += block_lo // denom
            upper += -((-block_hi) // denom)
            a += width
            blocks += 1
    # Tail <= 2^(-accuracy-3). All interpolated indices together have the same allowance.
    radius = (1 + bool(blocks)) << (scale-accuracy-3)
    lower -= radius
    upper += radius
    if upper-lower > 2 << (scale-accuracy):
        raise ArithmeticError('roundoff enclosure exceeds requested radius')
    return dict(lo=lower, hi=upper, scale=scale, M=M, degree=degree,
                kernel_calls=calls, blocks=blocks, backend=backend, seconds=perf_counter()-started)


def decimal_bound(value, scale, upper):
    with localcontext() as ctx:
        ctx.prec = max(30, (scale + abs(value).bit_length())*30103//100000 + 12)
        ctx.rounding = ROUND_CEILING if upper else ROUND_FLOOR
        return Decimal(value) / Decimal(1 << scale)



def l_value_interval(D, result):
    """Give enclosing decimal endpoints for L(1,chi_D) = 2hR/sqrt(D)."""
    lo = decimal_bound(result['lo'], result['scale'], False)
    hi = decimal_bound(result['hi'], result['scale'], True)
    with localcontext() as ctx:
        ctx.prec = max(35, result['scale']*30103//100000+20)
        root = Decimal(D).sqrt()
        root_lo, root_hi = root.next_minus(), root.next_plus()
        ctx.rounding = ROUND_FLOOR
        lower = 2*lo/(root_hi if lo >= 0 else root_lo)
        ctx.rounding = ROUND_CEILING
        upper = 2*hi/(root_lo if hi >= 0 else root_hi)
    return lower,upper

def main():
    ap = argparse.ArgumentParser(description=__doc__, epilog='Squarefreeness of the radicand is a promised input condition.')
    ap.add_argument('number', help='squarefree positive radicand, or use --discriminant; a path with its decimal integer is also accepted')
    ap.add_argument('--discriminant', action='store_true')
    ap.add_argument('--accuracy', type=int, default=0, help='absolute error at most 2^-accuracy in hR')
    ap.add_argument('--max-terms', type=int, default=10_000_000, help='maximum endpoint for an actual evaluation')
    ap.add_argument('--plan', action='store_true', help='compute certified truncation endpoint without evaluating')
    ap.add_argument('--direct', action='store_true', help='disable block interpolation')
    ap.add_argument('--no-sieve', action='store_true', help='use the original per-index character backend')
    ap.add_argument('--python', action='store_true', help='use portable Python character moments')
    args = ap.parse_args()
    n = int(args.number) if args.number.isdecimal() else int(Path(args.number).read_text().strip())
    D = n if args.discriminant or n%4 == 1 else 4*n
    M, degree, _ = plan(D, args.accuracy)
    print('discriminant bits:', D.bit_length(), 'endpoint:', M, 'interpolation degree:', degree)
    if args.plan:
        return
    try:
        r = enclose(D,args.accuracy,direct=args.direct,force_python=args.python,max_terms=args.max_terms,use_sieve=not args.no_sieve)
    except ValueError as exc:
        ap.error(str(exc))
    print('hR lower:', decimal_bound(r['lo'],r['scale'],False))
    print('hR upper:', decimal_bound(r['hi'],r['scale'],True))
    print('L(1,chi) bounds:',*l_value_interval(D,r))
    print('kernel evaluations:',r['kernel_calls'],'blocks:',r['blocks'],'moment backend:',r['backend'])
    print('seconds:',round(r['seconds'],4))

if __name__ == '__main__':
    main()
