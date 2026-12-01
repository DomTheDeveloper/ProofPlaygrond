"""Exact square-block AP HiLo, with reusable BGS polynomial per block scale.
A complete exclusion is only as strong as the supplied domain promise.
Work caps count scale-length units (B per prep and B per requested block),
not bit operations or wall time. Backend LIMIT is never an exclusion.
"""
from pathlib import Path
import math, subprocess

def plan(L,U,max_B=65536,max_units=1_000_000,max_blocks=1024):
    """Cover odd coordinates in [L,U] with disjoint AP blocks of length B^2.
    Greedy largest powers of four; charge shared prep and per-query scale.
    Returns plan, uncovered odd-coordinate count, charged units.
    """
    if not (type(max_B) is int and 1<=max_B<=65536 and max_B&(max_B-1)==0):
        raise ValueError('max_B must be a power of two in [1,65536]')
    if any(type(v) is not int or v<0 for v in (max_units,max_blocks)):
        raise ValueError('nonnegative integer budgets required')
    L|=1;n=max(0,(U-L)//2+1);groups={};units=blocks=0
    while n and blocks<max_blocks:
        B=min(max_B,1<<((n.bit_length()-1)//2))
        while B and units+B*(1+(B not in groups))>max_units:B//=2
        if not B:break
        units+=B*(1+(B not in groups));groups.setdefault(B,[]).append(L);L+=2*B*B;n-=B*B;blocks+=1
    return groups,n,units

def check_window(N,L,U,*,max_B=65536,max_units=1_000_000,max_blocks=1024,executable=None):
    if not all(type(v) is int for v in (N,L,U)) or not 2<=L<=U<N or N%2==0:
        raise ValueError('odd N and proper positive inclusive window required')
    groups,pending,units=plan(L,U,max_B,max_units,max_blocks)
    exe=str(Path(executable or Path(__file__).with_name('reuse')).resolve())
    excluded=limits=0;setup=query=0.0
    for B,starts in groups.items():
        data=f'{N} {B} {len(starts)}\n'+''.join(f'{x} 2\n' for x in starts)
        lines=subprocess.run([exe],input=data,text=True,capture_output=True,check=True).stdout.splitlines()
        if len(lines)!=1+len(starts):raise RuntimeError('unexpected backend reply')
        tag,status,f,t=lines[0].split();setup+=float(t)
        if tag!='PREP' or status not in ('OK','FOUND','LIMIT'):raise RuntimeError('invalid preparation reply')
        for row in lines[1:]:
            s,v,f,t=row.split();f=int(f);query+=float(t)
            if s=='FOUND':
                if not 1<f<N or N%f:raise RuntimeError('invalid backend factor')
                return dict(status='FACTORED',factors=sorted((f,N//f)),units=units,excluded_odd=excluded,setup_seconds=setup,query_seconds=query)
            if s=='EMPTY':
                if status!='OK' or math.gcd(int(v),N)!=1:raise RuntimeError('bad empty certificate')
                excluded+=B*B
            elif s=='LIMIT':limits+=B*B
            else:raise RuntimeError('invalid backend reply')
    return dict(status='EMPTY' if pending+limits==0 else 'UNKNOWN',factors=None,units=units,excluded_odd=excluded,pending_odd=pending+limits,setup_seconds=setup,query_seconds=query)

def hilo(N,R,*,domain=None,**kwargs):
    """Promise: N=pq for distinct odd primes p>q, with p in domain if given.
    Return HIGHER/LOWER/FOUND only with a global witness or whole-side exclusion.
    The default domain is unconditional under the semiprime promise.
    """
    if type(N) is not int or type(R) is not int or N<15 or N%2==0:raise ValueError('distinct odd semiprime promise required')
    L,U=domain if domain is not None else (math.isqrt(N)+1,N//3)
    if not math.isqrt(N)<L<=U<N:raise ValueError('larger-factor interval required')
    if R<L:return dict(direction='HIGHER',reason='domain')
    if R>U:return dict(direction='LOWER',reason='domain')
    if N%R==0:return dict(direction='FOUND',factors=sorted((R,N//R)))
    sides=[(L,R-1,'HIGHER'),(R+1,U,'LOWER')];sides.sort(key=lambda row:row[1]-row[0]+1)
    budget=kwargs.get('max_units',1_000_000);blocks=kwargs.get('max_blocks',1024)
    # Split both budgets between sides. If the first certifies the cut, stop.
    out=[]
    for i,(a,b,d) in enumerate(sides):
        if a>b:return dict(direction=d,reason='empty domain side',attempts=out)
        kw=dict(kwargs);kw.update(max_units=budget//2 if i==0 else budget-sum(v['units'] for v in out),max_blocks=blocks//2 if i==0 else blocks-blocks//2)
        v=check_window(N,a,b,**kw);out.append(v)
        if v['status']=='FACTORED':
            p=max(v['factors']);return dict(direction='FOUND' if p==R else 'HIGHER' if p>R else 'LOWER',factors=v['factors'],attempts=out)
        if v['status']=='EMPTY':return dict(direction=d,attempts=out)
    return dict(direction='UNKNOWN',attempts=out)
