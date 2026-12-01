"""Rank the possible half-sums, then certify larger-prime tooth decisions under a budget."""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import isqrt

from power_congruences import dyadic_half_sum
from residues import ATLAS_PRIMES, square_table

WIDE_PRIMES = ATLAS_PRIMES + (23, 29, 31, 37, 41, 43, 47)
EXTENDED_PRIMES = WIDE_PRIMES + (53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
WIDTH = 4096


def _repeater(period, width):
    length = period * ((width + 2*period - 2) // period)
    return ((1 << length)-1) // ((1 << period)-1)


def _packed(flags):
    data = bytearray((len(flags)+7)//8)
    for j, ok in enumerate(flags):
        if ok:
            data[j//8] |= 1 << (j % 8)
    return int.from_bytes(data, 'little')


def _square_rows(m, width, strict=False):
    flags, _ = square_table(m)
    # On an odd prime this omits exactly the tangent class when strict=True.
    accept = bytes(ok and (not strict or j != 0) for j,ok in enumerate(flags))
    squares = tuple(a*a % m for a in range(m))
    repeat = _repeater(m,width)
    return tuple(_packed([accept[(a2-r) % m] for a2 in squares]) * repeat for r in range(m))


class HalfSumIndex:
    """Shared index for the frozen prime and prime-square variants used in the study."""
    def __init__(self, primes=WIDE_PRIMES, *, lift='sparse', dyadic=True, width=WIDTH):
        if width < 1 or lift not in ('prime','sparse','dense'):
            raise ValueError("invalid index width or lift strategy")
        primes = tuple(primes)
        if len(set(primes)) != len(primes) or any(
                p < 3 or not p%2 or any(p%d == 0 for d in range(3,isqrt(p)+1,2)) for p in primes):
            raise ValueError("expected distinct odd primes")
        self.width = width
        self.plain = []
        self.sparse = []
        if dyadic:
            repeat = _repeater(16,width)
            rows = tuple(_packed([dyadic_half_sum(r,a) for a in range(16)])*repeat if r%2 else 0
                         for r in range(32))
            self.plain.append((32,16,rows))
        for p in primes:
            if lift == 'sparse':
                roots = [None]*p
                for u in range(1,(p+1)//2):
                    roots[u*u%p] = (u,pow(2*u,-1,p))
                stripe = _repeater(p*p,width) & ((1 << width)-1)
                self.sparse.append((p,_square_rows(p,width,strict=True),tuple(roots),stripe))
            else:
                m = p if lift == 'prime' else p*p
                self.plain.append((m,m,_square_rows(m,width)))

    def prepare(self, n, omit=(), *, include_dyadic=True):
        plain = [(period,rows[n%key]) for key,period,rows in self.plain
                 if include_dyadic or key != 32]
        lifted = []
        for p,rows,roots,stripe in self.sparse:
            if p in omit:
                continue
            mod = p*p
            r2 = n % mod
            if not r2:                          # a*a - 0 is always a square
                continue
            r = r2 % p
            root = roots[r]
            if root is None:
                plain.append((p,rows[r]))
            else:
                u,inv = root
                lifted_root = u + p*(((r2-u*u)//p * inv) % p)
                lifted.append((p,rows[r],mod,stripe,lifted_root))
        return plain,lifted

    def block(self, prepared, start, count):
        """Bit j admits a=start+j. The same result is used by all online policies."""
        if not 0 <= count <= self.width:
            raise ValueError("count is outside the indexed block width")
        mask = (1 << count)-1
        plain,lifted = prepared
        for m,row in plain:
            mask &= row >> (start%m)
            if not mask:
                return 0
        for p,row,m,stripe,u in lifted:
            phase = start % m
            good = row >> (phase % p)
            good |= stripe << ((u-phase) % m)
            good |= stripe << ((-u-phase) % m)
            mask &= good
            if not mask:
                break
        return mask


@lru_cache(maxsize=1)
def default_fiber_index():
    return HalfSumIndex()


class RankedHalfSums:
    def __init__(self, n, low_a, high_a, shared):
        self.low, self.high = low_a, high_a
        self.width = shared.width
        self.blocks = []
        self.prefix = [0]
        prepared = shared.prepare(n)
        for a in range(low_a,high_a+1,self.width):
            mask = shared.block(prepared,a,min(self.width,high_a-a+1))
            self.blocks.append(mask)
            self.prefix.append(self.prefix[-1]+mask.bit_count())

    @property
    def survivor_count(self):
        return self.prefix[-1]

    @property
    def block_count(self):
        return len(self.blocks)

    def count_through(self, a):
        if a < self.low:
            return 0
        if a >= self.high:
            return self.prefix[-1]
        i,j = divmod(a-self.low,self.width)
        return self.prefix[i]+(self.blocks[i] & ((1 << (j+1))-1)).bit_count()

    def candidates(self, lo, hi, reverse):
        """Visit the chosen side starting at the cut. Empty blocks need no digit tests."""
        if hi < lo:
            return
        lo_i,lo_j = divmod(lo-self.low,self.width)
        hi_i,hi_j = divmod(hi-self.low,self.width)
        # Prefix ranks skip empty leading and trailing blocks.
        first_rank, end_rank = self.count_through(lo-1), self.count_through(hi)
        if end_rank <= first_rank:
            return
        first = max(lo_i,bisect_right(self.prefix,first_rank)-1)
        last = min(hi_i,bisect_left(self.prefix,end_rank)-1)
        block_ids = range(last,first-1,-1) if reverse else range(first,last+1)
        for i in block_ids:
            mask = self.blocks[i]
            if i == lo_i:
                mask &= -(1 << lo_j)
            if i == hi_i:
                mask &= (1 << (hi_j+1))-1
            base = self.low+i*self.width
            while mask:
                if reverse:
                    j = mask.bit_length()-1
                    mask ^= 1 << j
                else:
                    bit = mask & -mask
                    j = bit.bit_length()-1
                    mask ^= bit
                yield base+j


def public_bounds(n, lower, upper):
    if n < 2 or lower < 2 or upper <= lower:
        raise ValueError("expected N >= 2 and 2 <= lower < upper")
    root = isqrt(n)
    q0 = max(lower,(n+upper-1)//upper)
    if q0 > root:
        return root+1,root,root+1,root
    return (root+1,min(upper,n//lower),root+int(root*root<n),(q0+n//q0)//2)


def setup(n, bounds, shared, max_blocks):
    if max_blocks is not None and max_blocks < 0:
        raise ValueError("max_blocks must be nonnegative or None")
    low_x,high_x,low_a,high_a = bounds
    count = max(0,high_a-low_a+1)
    blocks = (count+shared.width-1)//shared.width
    if low_x > high_x or not count or (max_blocks is not None and blocks > max_blocks):
        return None
    return RankedHalfSums(n,low_a,high_a,shared)


def _finish_pair(n, p, lower, upper):
    q,rem = divmod(n,p)
    return (q,p) if not rem and lower<=q<p<=upper and q*p == n else None


def decide(n, lower, upper, bounds, ranked, max_squares=16, trace=False):
    if max_squares < 0:
        raise ValueError("the square budget must be nonnegative")
    low_x,high_x,low_a,high_a = bounds
    out = {"status": "outside_bounds", "pair": None, "square_tests": 0, "certified_steps": 0,
           "attempted_steps": 0, "half_sum_positions":max(0,high_a-low_a+1),
           "blocks":ranked.block_count if ranked is not None else 0,
           "survivors":ranked.survivor_count if ranked is not None else None}
    if trace:
        out["trace"] = []
    if n%2 == 0:
        out["pair"] = _finish_pair(n,n//2,lower,upper)
        out["status"] = "factor" if out["pair"] else "outside_bounds"
        return out
    if low_x > high_x or low_a > high_a:
        return out
    if ranked is None:
        out["status"] = "span_budget"
        return out
    if not ranked.survivor_count:
        out["status"] = "no_local_candidate"
        return out
    witness = None
    while low_x < high_x:
        x = (low_x+high_x)//2
        cut = (x*x+n)//(2*x)
        out["attempted_steps"] += 1
        if witness:
            higher = witness[1] > x
        else:
            left = ranked.count_through(min(high_a,cut)) - ranked.count_through(low_a-1)
            if cut < low_a:
                left = 0
            total = ranked.count_through(high_a)-ranked.count_through(low_a-1)
            right = total-left
            if left == 0 or right == 0:
                higher = left == 0  # F5: an empty side certifies the opposite side.
            else:
                test_left = left <= right
                a0,a1 = (low_a,min(high_a,cut)) if test_left else (max(low_a,cut+1),high_a)
                for a in ranked.candidates(a0,a1,reverse=test_left):
                    if out["square_tests"] == max_squares:
                        out["status"] = "square_budget"
                        if trace:
                            out["trace"].append((x,None))
                        return out
                    out["square_tests"] += 1
                    z = a*a-n
                    d = isqrt(z)
                    if d*d == z:
                        witness = _finish_pair(n,a+d,lower,upper)
                        if witness:
                            break
                higher = witness[1]>x if witness else test_left
        if trace:
            out["trace"].append((x,higher))
        out["certified_steps"] += 1
        if higher:
            low_x = x+1
            low_a = max(low_a,cut+1)
        else:
            high_x = x
            high_a = min(high_a,cut)
    out["pair"] = _finish_pair(n,low_x,lower,upper)
    out["status"] = "factor" if out["pair"] else "unverified_leaf"
    return out


def search_tooth(n, lower, upper, *, max_blocks=256, max_squares=16, shared=None, trace=False):
    """All direction guarantees are conditional on distinct primes in the supplied interval."""
    if max_blocks is not None and max_blocks < 0:
        raise ValueError("max_blocks must be nonnegative or None")
    bounds = public_bounds(n,lower,upper)
    if n%2 == 0:
        return decide(n,lower,upper,bounds,None,max_squares,trace)
    shared = default_fiber_index() if shared is None else shared
    ranked = setup(n,bounds,shared,max_blocks)
    return decide(n,lower,upper,bounds,ranked,max_squares,trace)
