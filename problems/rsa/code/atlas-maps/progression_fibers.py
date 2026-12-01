"""Use the same modular screens along short CRT lists of arithmetic progressions."""
from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import prod

from power_congruences import dyadic_half_sum
from power_fiber_search import (EXTENDED_PRIMES, WIDTH, HalfSumIndex, RankedHalfSums,
                                decide, public_bounds)
from residues import square_table


def _small_rows(p):
    """Minimal periods for the prime-square screen, including nonunit product rows."""
    m = p*p
    qr,_ = square_table(m)
    rows = []
    for r in range(m):
        if r == 0:
            rows.append((1,(0,)))
            continue
        # Unit discriminants lift at every position above a prime class.
        period = m if r%p and pow(r%p,(p-1)//2,p)==1 else p
        row = tuple(a for a in range(period) if qr[(a*a-r)%m])
        rows.append((period,row))
    return tuple(rows)


def _dyadic_rows():
    rows=[]
    for r in range(32):
        if r%2 == 0:
            rows.append((1,()))
            continue
        period = {1:8,3:4,5:16,7:4}[r%8]
        rows.append((period,tuple(a for a in range(period) if dyadic_half_sum(r,a))))
    return tuple(rows)


def _join(period, classes, m, new_classes):
    if m == 1:
        return period,classes
    inv = pow(period,-1,m)
    return period*m,tuple(c+period*(((a-c)*inv)%m) for c in classes for a in new_classes)


def _lanes(low, high, step, classes, width):
    lanes=[]
    cells=blocks=0
    for c in classes:
        first=low+(c-low)%step
        if first<=high:
            count=1+(high-first)//step
            lanes.append((first,count))
            cells+=count
            blocks+=(count+width-1)//width
    return lanes,cells,blocks


class SortedHalfSums:
    def __init__(self, values, blocks):
        self.values=sorted(values)
        self.block_count=blocks

    @property
    def survivor_count(self):
        return len(self.values)

    def count_through(self, a):
        return bisect_right(self.values,a)

    def candidates(self, lo, hi, reverse):
        a,b = bisect_left(self.values,lo),bisect_right(self.values,hi)
        indices=range(b-1,a-1,-1) if reverse else range(a,b)
        for i in indices:
            yield self.values[i]


class ProgressionIndex:
    def __init__(self, primes=EXTENDED_PRIMES, *, width=WIDTH, max_lanes=256, short_blocks=2):
        if max_lanes<1 or short_blocks<0:
            raise ValueError("expected a positive lane limit and a nonnegative short-span threshold")
        primes=tuple(primes)
        self.width=width
        self.max_lanes=max_lanes
        self.short_blocks=short_blocks
        self.screen=HalfSumIndex(primes,lift='sparse',dyadic=True,width=width)
        self.prime_period=prod(p*p for p in primes)
        self.dyadic=_dyadic_rows()
        self.small=tuple((p,_small_rows(p)) for p in (3,5,7,11) if p in primes)

    def layout(self, n, low, high):
        step,classes = self.dyadic[n%32]
        lanes,cells,blocks=_lanes(low,high,step,classes,self.width)
        chosen=(blocks,cells,step,lanes,())
        included=[]
        for p,rows in self.small:
            m,values=rows[n%(p*p)]
            if len(classes)*len(values)>self.max_lanes:
                continue
            step,classes=_join(step,classes,m,values)
            included.append(p)
            lanes,cells,blocks=_lanes(low,high,step,classes,self.width)
            # Break equal block counts by the number of candidate positions.
            if (blocks,cells) < chosen[:2]:
                chosen=(blocks,cells,step,lanes,tuple(included))
        return chosen

    def setup(self,n,bounds,max_blocks=256):
        if max_blocks is not None and max_blocks<0:
            raise ValueError("the block budget must be nonnegative or None")
        x0,x1,low,high=bounds
        if high<low or x1<x0:
            return None,dict(layout='empty',projected_cells=0,planned_blocks=0,lanes=0,stride=1)
        raw_blocks=(high-low+self.width)//self.width
        if raw_blocks<=self.short_blocks or len(self.dyadic[n%32][1])>self.max_lanes:
            ranked = (RankedHalfSums(n,low,high,self.screen)
                      if max_blocks is None or raw_blocks<=max_blocks else None)
            if ranked is not None or len(self.dyadic[n%32][1])>self.max_lanes:
                return ranked,dict(
                    layout='contiguous', projected_cells=high-low+1, planned_blocks=raw_blocks,
                    lanes=1, stride=1)
        blocks,cells,step,lanes,used=self.layout(n,low,high)
        meta=dict(layout='progressions',projected_cells=cells,planned_blocks=blocks,lanes=len(lanes),stride=step,
                  prefix_primes=list(used))
        if max_blocks is not None and blocks>max_blocks:
            return None,meta
        remainder=self.prime_period//prod(p*p for p in used)
        inv=pow(step,-1,remainder)
        virtual_n=(n%remainder)*inv*inv%remainder
        # The dyadic test was already consumed by the progression prefix. Only the
        # prime-square rules act in j=(a-first)/step; their periods are odd.
        prepared=self.screen.prepare(virtual_n,omit=used,include_dyadic=False)
        values=[]
        for first,count in lanes:
            origin=first*inv%remainder
            for j in range(0,count,self.width):
                bits=self.screen.block(prepared,origin+j,min(self.width,count-j))
                while bits:
                    bit=bits & -bits
                    values.append(first+step*(j+bit.bit_length()-1))
                    bits^=bit
        return SortedHalfSums(values,blocks),meta


@lru_cache(maxsize=1)
def default_progressions():
    return ProgressionIndex()


def search_progressions(n,lower,upper,*,max_blocks=256,max_squares=16,shared=None,trace=False):
    bounds=public_bounds(n,lower,upper)
    if max_blocks is not None and max_blocks<0:
        raise ValueError("expected nonnegative max_blocks or None")
    if n%2==0:
        return decide(n,lower,upper,bounds,None,max_squares,trace)
    shared=default_progressions() if shared is None else shared
    ranked,meta=shared.setup(n,bounds,max_blocks)
    out=decide(n,lower,upper,bounds,ranked,max_squares,trace)
    out.update(meta)
    return out
