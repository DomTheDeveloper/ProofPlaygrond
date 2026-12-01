"""Streaming missing-sum extraction using the repository's exact residue screens.

A successful return is an independently checked proper factorization. An exhausted
sum interval is a statement about that interval, not a primality conclusion.
"""
from __future__ import annotations
from bisect import bisect_left, bisect_right
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter_ns
import pickle
import resource
import sys

from power_fiber_search import EXTENDED_PRIMES
from progression_fibers import ProgressionIndex, _join, _lanes
from residues import sum_residues, square_table


def balanced_sum_interval(n: int) -> tuple[int, int]:
    """Contains p+q under the explicit promise 1 < q <= p <= 2*q, p*q=N."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 4:
        raise ValueError('expected integer N >= 4')
    low = isqrt(4*n)
    low += low*low < 4*n
    return low, isqrt((9*n)//2)


def deep_size(obj, seen=None):
    """Python object graph size; includes values but not imported modules/classes."""
    if seen is None:
        seen = set()
    if id(obj) in seen:
        return 0
    seen.add(id(obj))
    out = sys.getsizeof(obj)
    if isinstance(obj, dict):
        out += sum(deep_size(k,seen)+deep_size(v,seen) for k,v in obj.items())
    elif isinstance(obj, (list,tuple,set,frozenset)):
        out += sum(deep_size(x,seen) for x in obj)
    elif hasattr(obj,'__dict__'):
        out += deep_size(vars(obj),seen)
    return out


class StreamingIndex:
    """Reusable packed screens and an optional public prefix optimizer.

    optimize=False retains the prior greedy prefix selection. The optimized
    selection considers extra existing prime-square screens up to23 and only
    runs above prefix_min_blocks planned blocks. Block width remains explicit.
    """
    def __init__(self, primes=EXTENDED_PRIMES, *, width=4096, max_lanes=256,
                 dyadic_bits=0, triadic_power=0, optimize=True, prefix_min_blocks=256):
        if dyadic_bits not in (0,*range(5,17)) or triadic_power not in (0,*range(2,9)):
            raise ValueError('optional local lifts: dyadic_bits=0 or 5..16, triadic_power=0 or 2..8')
        if not isinstance(optimize,bool) or not isinstance(prefix_min_blocks,int) or isinstance(prefix_min_blocks,bool) or prefix_min_blocks<0:
            raise ValueError('optimize must be boolean; prefix_min_blocks must be a nonnegative integer')
        start = perf_counter_ns()
        self.optimize=optimize
        self.prefix_min_blocks=prefix_min_blocks
        self.dyadic_bits=dyadic_bits
        self.triadic_power=triadic_power
        self.local_square_tables={}
        for m in ((1<<dyadic_bits) if dyadic_bits else 0,3**triadic_power if triadic_power else 0):
            if m:
                flags=bytearray(m)
                for a in range(m):
                    flags[a*a%m]=1
                self.local_square_tables[m]=bytes(flags)
        self.primes = tuple(primes)
        self.base = ProgressionIndex(self.primes,width=width,max_lanes=max_lanes)
        self.width = width
        # These additional QR flags are shared across N; selected local rows
        # are N-specific setup. Nonresidue and nonsingular periods collapse
        # before any CRT combinations are materialized.
        self.prefix_flags={p:square_table(p*p)[0] for p in self.primes
                           if optimize and 11<p<=23}
        self.build_ns = perf_counter_ns()-start
        # These diagnostics are not required to construct or query the index.
        diag = perf_counter_ns()
        payload=(self.base,self.local_square_tables,self.prefix_flags) if self.local_square_tables or self.prefix_flags else self.base
        self.serialized_bytes = len(pickle.dumps(payload,protocol=5))
        self.python_graph_bytes = deep_size(payload)
        self.diagnostics_ns = perf_counter_ns()-diag

    def layout(self,n,low,high):
        """Choose among exact prefixes by projected blocks, then positions.

        Higher-power QR tables are reusable; their N-specific admissible rows
        are charged to query setup. The baseline layout remains a candidate,
        so a higher lift cannot increase planned blocks under this objective.
        """
        chosen=self.base.layout(n,low,high)
        if not self.local_square_tables:
            if self.optimize and chosen[0]>=self.prefix_min_blocks:
                return self._choose_prefix(n,low,high,[self.base.dyadic[n%32]],chosen)
            return chosen
        dyadic=[self.base.dyadic[n%32]]
        if self.dyadic_bits and n%8==1:
            modulus=1<<self.dyadic_bits
            flags=self.local_square_tables[modulus]
            residue=n%modulus
            row=tuple(a for a in range(modulus) if flags[(a*a-residue)%modulus])
            # Reduce redundant 2-adic periods exactly, retaining every class.
            while modulus%2==0:
                half=modulus//2
                left=tuple(a for a in row if a<half)
                if tuple(a-half for a in row if a>=half)!=left:
                    break
                modulus,row=half,left
            dyadic.append((modulus,row))
        triadic=None
        if self.triadic_power and n%3:
            modulus=3**self.triadic_power
            flags=self.local_square_tables[modulus]
            residue=n%modulus
            triadic=(modulus,tuple(a for a in range(modulus) if flags[(a*a-residue)%modulus]))
        for period,classes in dyadic:
            if len(classes)>self.base.max_lanes:
                continue
            for lift3 in (False,True) if triadic else (False,):
                step,rows=period,classes
                lanes,cells,blocks=_lanes(low,high,step,rows,self.width)
                if (blocks,cells)<chosen[:2]:
                    chosen=(blocks,cells,step,lanes,())
                included=[]
                for p,table in self.base.small:
                    m,values=triadic if p==3 and lift3 else table[n%(p*p)]
                    if len(rows)*len(values)>self.base.max_lanes:
                        continue
                    step,rows=_join(step,rows,m,values)
                    included.append(p)
                    lanes,cells,blocks=_lanes(low,high,step,rows,self.width)
                    if (blocks,cells)<chosen[:2]:
                        chosen=(blocks,cells,step,lanes,tuple(included))
        if self.optimize and chosen[0]>=self.prefix_min_blocks:
            chosen=self._choose_prefix(n,low,high,dyadic,chosen)
        return chosen

    def _choose_prefix(self,n,low,high,dyadic,chosen):
        """Consider all lane-feasible subsets; materialize the eight best estimates.

        Every candidate consumes a screen already present in the base index.
        The old greedy layout remains eligible. Public estimates rank possible
        prefixes; exact block and cell counts choose among materialized ones.
        """
        choices=[(p,*table[n%(p*p)]) for p,table in self.base.small]
        for p,flags in self.prefix_flags.items():
            r2=n%(p*p)
            if not r2:
                continue
            period=p*p if r2%p and pow(r2%p,(p-1)//2,p)==1 else p
            row=tuple(a for a in range(period) if flags[(a*a-r2)%(p*p)])
            choices.append((p,period,row))
        choices=[c for c in choices if c[1]>1]
        span=high-low+1
        proposals=[]
        for dperiod,dclasses in dyadic:
            if len(dclasses)>self.base.max_lanes:
                continue
            states=[(dperiod,len(dclasses),())]
            for i,(_,period,row) in enumerate(choices):
                states += [(m*period,c*len(row),used+(i,)) for m,c,used in states
                           if c*len(row)<=self.base.max_lanes]
            for modulus,classes,used in states:
                # Approximate how many lanes meet the last slab; no hidden
                # factor information or sample labels enter this objective.
                full,tail=divmod(span,modulus*self.width)
                blocks=full*classes+min(classes,(tail*classes+modulus-1)//modulus)
                cells=(span*classes+modulus-1)//modulus
                proposals.append((blocks,cells,classes,dperiod,dclasses,used))
        for _,_,_,step,classes,selected in sorted(proposals,key=lambda x:x[:3])[:8]:
            used=[]
            for i in selected:
                p,m,row=choices[i]
                step,classes=_join(step,classes,m,row)
                used.append(p)
            lanes,cells,blocks=_lanes(low,high,step,classes,self.width)
            if (blocks,cells)<chosen[:2]:
                chosen=(blocks,cells,step,lanes,tuple(used))
        return chosen

    def prepare(self,n,omit=(),*,include_dyadic=True):
        return self.base.screen.prepare(n,omit=omit,include_dyadic=include_dyadic)

    def block(self,prepared,start,count):
        return self.base.screen.block(prepared,start,count)


@lru_cache(maxsize=1)
def default_index():
    return StreamingIndex()


def _args(n, low, high, blocks, squares):
    if any(not isinstance(v,int) or isinstance(v,bool) for v in (n,low,high)):
        raise ValueError('N and interval endpoints must be Python integers')
    if n < 4 or high < low:
        raise ValueError('expected N >= 4 and ordered inclusive sum interval')
    for value in (blocks,squares):
        if value is not None and (not isinstance(value,int) or isinstance(value,bool) or value < 0):
            raise ValueError('budgets must be nonnegative integers or None')


def _split(n, s):
    d2 = s*s-4*n
    if d2 < 0:
        return None
    d = isqrt(d2)
    if d*d != d2 or (s-d)%2:
        return None
    q,p = (s-d)//2,(s+d)//2
    return (q,p) if 1<q<=p and q*p==n else None


def extract_sum(n: int, sum_low: int, sum_high: int, *, shared=None,
                max_blocks=4096, max_squares=10000, warmup_blocks=1, direct_squares=1):
    """Search a declared sum interval, screening bounded blocks before exact tests.

    Only N, the interval, budgets, and reusable residue tables enter this function.
    The interval can be arbitrary; balanced_sum_interval supplies one only under
    its documented factor-ratio promise. Timings are nanoseconds. peak_rss_kib
    is the Linux process high-water mark, not isolated incremental query memory.
    direct_squares is a cheap Fermat warmup charged to the same square budget;
    it is disabled when max_blocks is zero. Constructor and diagnostic costs
    are disclosed separately and must be charged for a cold shared index.
    """
    _args(n,sum_low,sum_high,max_blocks,max_squares)
    if not isinstance(warmup_blocks,int) or isinstance(warmup_blocks,bool) or warmup_blocks < 0:
        raise ValueError('warmup_blocks must be a nonnegative integer')
    if not isinstance(direct_squares,int) or isinstance(direct_squares,bool) or direct_squares < 0:
        raise ValueError('direct_squares must be a nonnegative integer')
    shared = default_index() if shared is None else shared
    started = perf_counter_ns()
    # The public promise is only needed for interval completeness. Residue
    # rejection and an accepted proper split hold for every odd integer N.
    root = isqrt(n)
    first_a = max((sum_low+1)//2,root+int(root*root<n))
    high_a = sum_high//2
    result = dict(status='exhausted',pair=None,N=str(n),bits=n.bit_length(),
                  sum_interval=[str(sum_low),str(sum_high)],
                  half_sum_interval=[str(first_a),str(high_a)],
                  blocks=0,projected_positions=0,local_survivors=0,square_tests=0,direct_square_tests=0,
                  covered_sum_through=str(min(sum_high,2*first_a-1)),
                  layout=None,planned_blocks=0,lanes=0,stride=1,
                  build_ns=shared.build_ns,diagnostics_ns=shared.diagnostics_ns,
                  constructor_ns=shared.build_ns+shared.diagnostics_ns,optimized=shared.optimize,
                  index_serialized_bytes=shared.serialized_bytes,
                  index_python_graph_bytes=shared.python_graph_bytes,
                  max_blocks=max_blocks,max_squares=max_squares,block_width=shared.width,
                  direct_squares=direct_squares,
                  setup_ns=0,online_ns=0,verify_ns=0)
    verify_ns = 0
    setup_ns = 0
    setup_start = started

    def finish(status, pair=None):
        result['status'] = status
        result['pair'] = pair
        result['setup_ns'] = setup_ns
        result['verify_ns'] = verify_ns
        result['online_ns'] = max(0,perf_counter_ns()-started-setup_ns-verify_ns)
        result['total_ns'] = perf_counter_ns()-started
        result['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return result

    # For even N, the odd half-sum screens do not apply. This safe fast path
    # certifies a factor only when it belongs to the caller's sum interval.
    if n%2==0:
        result['covered_sum_through'] = str(sum_low-1)
        result['half_sum_interval'] = None
        setup_ns = perf_counter_ns()-setup_start
        start = perf_counter_ns()
        pair = (2,n//2) if n//2>=2 and sum_low<=2+n//2<=sum_high else None
        verify_ns += perf_counter_ns()-start
        return finish('factor' if pair else 'unsupported_even',pair)
    if first_a > high_a:
        result['covered_sum_through'] = str(sum_high)
        setup_ns = perf_counter_ns()-setup_start
        return finish('exhausted')
    # A small public Fermat prefix handles close pairs before residue setup.
    # It is disabled by either a zero block budget or a zero square budget.
    # Every exact test is charged to the common square cap, including repeats
    # that a later modular block may revisit after an unsuccessful warmup.
    if direct_squares and max_blocks!=0:
        a=first_a+(((n+1)//2-first_a)%2)
        direct_end=min(high_a,a+2*(direct_squares-1))
        while a<=direct_end and (max_squares is None or result['square_tests']<max_squares):
            result['square_tests']+=1
            result['direct_square_tests']+=1
            start=perf_counter_ns()
            pair=_split(n,2*a)
            verify_ns+=perf_counter_ns()-start
            if pair:
                setup_ns=perf_counter_ns()-setup_start-verify_ns
                result['layout']='direct_fermat'
                return finish('factor',pair)
            a+=2
    # Exact small-prime divisions are public work, not hidden input generation.
    for p in shared.primes:
        if n%p==0:
            q=n//p
            if 1<q and sum_low<=p+q<=sum_high:
                setup_ns = perf_counter_ns()-setup_start-verify_ns
                start=perf_counter_ns()
                pair=tuple(sorted((p,q))) if p*q==n else None
                verify_ns += perf_counter_ns()-start
                return finish('factor',pair)
    prepared = shared.prepare(n)
    setup_ns += perf_counter_ns()-setup_start-verify_ns

    def test_block(prepared, screen_start, first, step, count, contiguous=False):
        nonlocal verify_ns
        if max_blocks is not None and result['blocks'] >= max_blocks:
            return 'unknown',None
        bits=shared.block(prepared,screen_start,count)
        result['blocks'] += 1
        result['projected_positions'] += count
        result['local_survivors'] += bits.bit_count()
        while bits:
            bit = bits & -bits
            a = first+step*(bit.bit_length()-1)
            if max_squares is not None and result['square_tests']>=max_squares:
                if contiguous:
                    result['covered_sum_through']=str(min(sum_high,2*a-1))
                return 'unknown',None
            result['square_tests'] += 1
            start=perf_counter_ns()
            pair=_split(n,2*a)
            verify_ns += perf_counter_ns()-start
            if pair:
                return 'factor',pair
            bits ^= bit
        return None,None

    low_a=first_a
    for _ in range(warmup_blocks):
        if low_a>high_a:
            break
        count=min(shared.width,high_a-low_a+1)
        status,pair=test_block(prepared,low_a,low_a,1,count,True)
        if status:
            result['layout']='warmup'
            return finish(status,pair)
        low_a += count
        result['covered_sum_through']=str(min(sum_high,2*low_a-1))
    if low_a>high_a:
        result['covered_sum_through']=str(sum_high)
        result['layout']='contiguous'
        return finish('exhausted')

    phase_start=perf_counter_ns()
    blocks,cells,step,lanes,used=shared.layout(n,low_a,high_a)
    result.update(layout='progression_slabs',planned_blocks=blocks,
                  projected_total=cells,lanes=len(lanes),stride=step,prefix_primes=list(used))
    remainder=shared.base.prime_period//prod(p*p for p in used)
    inv=pow(step,-1,remainder)
    virtual_n=(n%remainder)*inv*inv%remainder
    prepared=shared.prepare(virtual_n,omit=used,include_dyadic=False)
    # Every lane's first point lies in [low_a,low_a+step). Slabs partition
    # [low_a,high_a] into intervals of width step*index.width. Thus after all
    # lanes in one slab finish, the complete interval prefix is certified.
    lanes=[(first,count,(first%remainder)*inv%remainder) for first,count in sorted(lanes)]
    setup_ns += perf_counter_ns()-phase_start
    slab_span=step*shared.width
    slab=0
    while low_a+slab*slab_span<=high_a:
        for first,count_total,origin in lanes:
            offset=slab*shared.width
            if offset>=count_total:
                continue
            count=min(shared.width,count_total-offset)
            start_a=first+step*offset
            screen_start=origin+offset
            status,pair=test_block(prepared,screen_start,start_a,step,count)
            if status:
                return finish(status,pair)
        slab += 1
        result['covered_sum_through']=str(min(sum_high,2*(low_a+slab*slab_span)-1))
    result['covered_sum_through']=str(sum_high)
    return finish('exhausted')


def _crt_build(mods, allowed):
    modulus=1
    residues=[0]
    for m,row in zip(mods,allowed):
        inv=pow(modulus,-1,m)
        residues=[r+modulus*(((a-r)*inv)%m) for r in residues for a in row]
        modulus *= m
    return modulus,residues


def crt_extract(n, sum_low, sum_high, *, primes=(3,5,7,11,13,17,19,23),
                max_table=1_000_000, max_outputs=100_000, mode='join', stop_on_factor=True):
    """Compare a cyclic CRT interval join with the upload's progression scan.

    mode='join' uses sorted CRT contributions and binary searches. Time includes
    every output, O(A log B + K), apart from arithmetic bit costs, for an interval
    shorter than the combined modulus. Multi-period intervals pay for each lift.
    mode='scan' visits each A-compatible progression position and tests B lookup.
    max_table limits each half-list and max_outputs limits exact candidate tests.
    """
    started=perf_counter_ns()
    _args(n,sum_low,sum_high,None,max_outputs)
    if mode not in ('join','scan') or max_table<1:
        raise ValueError('invalid mode or table budget')
    if n%2==0:
        raise ValueError('CRT extractor expects odd N')
    primes=tuple(primes)
    if len(set(primes))!=len(primes) or any(p<3 or p%2==0 or any(p%d==0 for d in range(3,isqrt(p)+1,2)) for p in primes):
        raise ValueError('expected distinct odd primes')
    result=dict(status='exhausted',pair=None,N=str(n),bits=n.bit_length(),mode=mode,
                setup_ns=0,online_ns=0,verify_ns=0,outputs=0,probes=0,binary_searches=0,
                sum_interval=[str(sum_low),str(sum_high)],table_A=0,table_B=0)
    verify=0
    def finish(status,pair=None):
        result.update(status=status,pair=pair,verify_ns=verify,
                      online_ns=max(0,perf_counter_ns()-started-result['setup_ns']-verify),
                      total_ns=perf_counter_ns()-started,
                      peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        return result
    base=[p for p in primes if n%p]
    mods=[4]+base
    allowed=[[(n+1)%4]]+[sum_residues(n,p) for p in base]
    # Balance actual cardinalities, not products of moduli.
    sides=[[],[]]
    sizes=[1,1]
    for i in sorted(range(len(mods)),key=lambda j:(-len(allowed[j]),-mods[j])):
        side=0 if sizes[0]<=sizes[1] else 1
        sides[side].append(i)
        sizes[side]*=len(allowed[i])
    result.update(planned_A=sizes[0],planned_B=sizes[1])
    if max(sizes)>max_table:
        result['setup_ns']=perf_counter_ns()-started
        return finish('table_budget')
    ma,ra=_crt_build([mods[i] for i in sides[0]],[allowed[i] for i in sides[0]])
    mb,rb=_crt_build([mods[i] for i in sides[1]],[allowed[i] for i in sides[1]])
    modulus=ma*mb
    result.update(table_A=len(ra),table_B=len(rb),modulus=str(modulus),classes=len(ra)*len(rb))
    found=None
    def check(s):
        nonlocal verify,found
        if max_outputs is not None and result['outputs']>=max_outputs:
            return 'unknown'
        result['outputs']+=1
        start=perf_counter_ns()
        pair=_split(n,s)
        verify+=perf_counter_ns()-start
        if pair:
            found=pair
            if stop_on_factor:
                return 'factor'
        return None
    if mode=='scan':
        rbs=set(rb)
        result['index_python_graph_bytes']=deep_size((ra,rb,rbs))
        result['setup_ns']=perf_counter_ns()-started
        for a in ra:
            s=sum_low+(a-sum_low)%ma
            while s<=sum_high:
                result['probes']+=1
                if s%mb in rbs:
                    status=check(s)
                    if status:
                        return finish(status,found)
                s+=ma
    else:
        ca=[a*(mb*pow(mb,-1,ma))%modulus for a in ra]
        cb=sorted(b*(ma*pow(ma,-1,mb))%modulus for b in rb)
        result['index_python_graph_bytes']=deep_size((ra,rb,ca,cb))
        result['setup_ns']=perf_counter_ns()-started
        # For s=ca+cb+k*M, each k whose shifted interval intersects [0,2M)
        # contributes a disjoint set of integer s candidates. This covers wrap
        # and arbitrary absolute interval positions without integer overflow.
        for a in ca:
            kmin=(sum_low-a-(modulus-1)+modulus-1)//modulus
            kmax=(sum_high-a)//modulus
            for k in range(kmin,kmax+1):
                lo=max(0,sum_low-a-k*modulus)
                hi=min(modulus-1,sum_high-a-k*modulus)
                if lo>hi:
                    continue
                left=bisect_left(cb,lo)
                right=bisect_right(cb,hi)
                result['binary_searches']+=2
                result['probes']+=1
                for j in range(left,right):
                    s=a+cb[j]+k*modulus
                    status=check(s)
                    if status:
                        return finish(status,found)
    return finish('factor' if found else 'exhausted',found)
