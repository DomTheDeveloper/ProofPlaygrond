"""Exact finite residue counts and search for a small portfolio of allowed layouts."""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from math import prod
import json
from pathlib import Path

# The other odd primes get their worst local counts in every proof case.
FLAGS = (3, 5, 7, 11, 13, 17)
PRIMES = FLAGS + (19, 23, 29, 31, 37, 41, 43, 47)
BUDGETS = (65536, 1048576)


def square_count(p, e):
    """Number of squares, including zero, in Z/(p^e), for p odd."""
    return 1+sum((p**j-p**(j-1))//2 for j in range(e,0,-2))


def local_count(p,e,residue):
    if not residue:
        return (p-1)*p**(e-1)//2
    if e==1:
        return (p+1)//2
    return (p-3)*p**(e-1)//2 + 2*square_count(p,e-2)


@lru_cache(maxsize=None)
def bounded_count(m,mask):
    if m==8:
        return 2
    p=next(v for v in PRIMES if m%v==0)
    e=1
    while p**e<m: e+=1
    assert p**e==m
    if p in FLAGS:
        return local_count(p,e,bool(mask & (1<<FLAGS.index(p))))
    return max(local_count(p,e,False),local_count(p,e,True))


@dataclass(frozen=True)
class Layout:
    left: tuple
    right: tuple
    k: int
    l: int

    @property
    def width(self):
        return (self.k*self.l-1)*prod(self.left)*prod(self.right)

    def max_cost(self,mask):
        return self.k*prod(bounded_count(m,mask) for m in self.left)+self.l*prod(bounded_count(m,mask) for m in self.right)

    def as_row(self):
        return [list(self.left),list(self.right),self.k,self.l]


def options(mask,budget):
    # The Pareto frontier only proposes layouts. The proof checks the final
    # portfolios directly and does not need any optimality claim about this step.
    frontier=[(2,8,(8,))]
    limit=budget**2//8
    for p in PRIMES:
        max_e=5 if p==3 else (3 if p in (5,7) else (2 if p<=19 else 1))
        choices=[(1,1,())]+[(bounded_count(p**e,mask),p**e,(p**e,)) for e in range(1,max_e+1)]
        best={}
        for r,m,mods in frontier:
            for count,mod,tail in choices:
                new_r=r*count
                if new_r<=limit and (new_r not in best or best[new_r][0]<m*mod):
                    best[new_r]=(m*mod,mods+tail)
        frontier=[]
        high=0
        for r,(m,mods) in sorted(best.items()):
            if m>high:
                frontier.append((r,m,mods))
                high=m
    return sorted(((m*(budget**2//(4*r)-1),r,m,mods) for r,m,mods in frontier),reverse=True)


def propose(mask,budget):
    width=0
    winner=None
    for upper,r,m,mods in options(mask,budget):
        if upper<=width: break
        subs=[(1,0)]
        for i,mod in enumerate(mods[:-1]):
            c=bounded_count(mod,mask)
            subs+= [(a*c,flags | (1<<i)) for a,flags in subs]
        for a,flags in subs:
            b=r//a
            if a+b>budget: continue
            # Iterate the side with the larger per-copy cost around the
            # continuous optimum. Exact width and cost decide acceptance.
            x,y,flipped=(a,b,False) if a>=b else (b,a,True)
            mid=budget//(2*x)
            for k in range(max(1,mid-3),min((budget-y)//x,mid+3)+1):
                l=(budget-k*x)//y
                w=m*(k*l-1)
                if w>width:
                    left=tuple(v for i,v in enumerate(mods) if flags>>i&1)
                    right=tuple(v for i,v in enumerate(mods) if not flags>>i&1)
                    winner=Layout(left,right,l if flipped else k,k if flipped else l)
                    width=w
    assert winner is not None and winner.max_cost(mask)<=budget
    return winner


def suite(budget):
    masks=range(1<<len(FLAGS))
    individual=[propose(mask,budget) for mask in masks]
    guarantee=min(layout.width for layout in individual)
    # A compact set cover for this attained width. Every selected layout
    # is rechecked on every profile in verify.py.
    proposals={layout for layout in individual if layout.width>=guarantee}
    remaining=set(masks)
    result=[]
    while remaining:
        layout=max(proposals,key=lambda x:(sum(x.max_cost(i)<=budget for i in remaining),x.width,x.left,x.right,x.k,x.l))
        served={i for i in remaining if layout.max_cost(i)<=budget}
        assert served
        remaining-=served
        result.append(layout.as_row())
    return {'budget':budget,'minimum_width':guarantee,'plans':result,
            'individual_plans':[x.as_row() for x in individual]}


if __name__=='__main__':
    out=[]
    for B in BUDGETS:
        s=suite(B)
        print(B,'width',s['minimum_width'],'plans',len(s['plans']),flush=True)
        out.append(s)
    Path(__file__).with_name('portfolios.json').write_text(json.dumps(out,indent=1)+'\n')
