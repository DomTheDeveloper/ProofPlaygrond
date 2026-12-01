"""Budgeted C/GMP cavity backend. Every factor is rechecked; LIMIT is never exclusion."""
from collections import deque
from fractions import Fraction
from pathlib import Path
import subprocess

def solve_cavity(n, window, *, executable=None, H=30, M=900,
                 max_cells=8, max_queries=256, max_targets=16, per_cell_queries=64):
    if type(n) is not int or n < 4 or len(window) != 2:
        raise ValueError('integer N >= 4 and inclusive interval required')
    L, U = window
    if type(L) is not int or type(U) is not int or not 2 <= L <= U < n:
        raise ValueError('require 2 <= L <= U < N')
    if any(type(x) is not int or not 0 <= x <= 2**64-1 for x in
           (H, M, max_cells, max_queries, max_targets, per_cell_queries)):
        raise ValueError('invalid unsigned budget or modulus')
    if not 1 <= H <= 10**6 or M < 1 or M % H or H*H % M:
        raise ValueError('require H | M | H^2 and H <= 10^6')
    if executable is None:
        executable = Path(__file__).resolve().parents[2] / 'papers' / 'cavity-lattice' / 'rank'
    exe = str(Path(executable).resolve())
    todo = deque([(L,U)]); cells = queries = targets = excluded = unresolved = 0
    while todo and cells < max_cells and queries < max_queries:
        lo, hi = todo.popleft()
        w = Fraction(n,lo*hi).limit_denominator(1024)
        a,b = (w.numerator,w.denominator) if 0 < w.numerator < 2**64 else (1,1)
        qcap = min(per_cell_queries,max_queries-queries)
        tcap = max_targets-targets
        out = subprocess.run([exe],input=f'{n} {lo} {hi} {H} {M} {a} {b} {qcap} {tcap}\n',text=True,capture_output=True,check=True).stdout.split()
        if len(out)!=4: raise RuntimeError('invalid C backend response')
        status,f,q,t = out; f,q,t = map(int,(f,q,t)); cells+=1;queries+=q;targets+=t
        if q<0 or t<0 or q>qcap or t>tcap: raise RuntimeError('backend exceeded budget')
        if status=='FOUND':
            if not 1<f<n or n%f: raise RuntimeError('invalid backend factor')
            return dict(status='factored',factors=tuple(sorted((f,n//f))),verified=True,
                        cells=cells,queries=queries,targets=targets,complete=False,window=(L,U))
        if status=='EMPTY': excluded+=1;continue
        if status=='INVALID': raise ValueError('C backend rejected input')
        if status!='LIMIT': raise RuntimeError('unrecognized backend status')
        if lo==hi: unresolved+=1;continue
        mid=(lo+hi)//2;todo.extend(((lo,mid),(mid+1,hi)))
    complete=not todo and not unresolved
    return dict(status='empty' if complete else 'unknown',factors=None,verified=False,
                cells=cells,queries=queries,targets=targets,excluded_cells=excluded,
                pending_cells=len(todo)+unresolved,complete=complete,window=(L,U))
