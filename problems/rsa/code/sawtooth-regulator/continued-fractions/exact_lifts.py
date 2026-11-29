"""Compare normalized coordinates over Q itself, including both quadratic embeddings."""
from collections import Counter
from math import gcd,isqrt
import json

from lifts import run,squarefree


class ExactField:
    def __init__(self,n,m):
        self.n,self.m,self.d=n,m,n*m
        self.root=isqrt(self.d)

    def multiply(self,one,two):
        x,y,w=one
        u,v,h=two
        return x*u+self.d*y*v,x*v+y*u,w*h

    @staticmethod
    def conjugate(z):
        return z[0],-z[1],z[2]

    @staticmethod
    def divide(row,k):
        x,y,h=row
        h*=k
        g=gcd(h,gcd(x%h,y%h))
        return x//g,y//g,h//g

    def public_x(self,row):
        return row[0]*pow(row[2],-1,self.n)%self.n

    def edges(self,r,s,limit,offsets,*,reduce_first=False):
        p,q=-s,r
        xm,x=s,r
        ym,y=1,0
        entered=False
        accepted=0
        seen=set()
        for i in range(10000+limit):
            if not reduce_first:
                if (p,q) in seen:
                    return
                seen.add((p,q))
            digit=(self.root+p+int(q<0))//q
            xm,x=x,digit*x+xm
            ym,y=y,digit*y+ym
            oldq=q
            p=digit*q-p
            q,rem=divmod(self.d-p*p,oldq)
            assert rem==0 and q
            if reduce_first:
                entered=entered or (0<p<=self.root and 0<q<=2*self.root)
                if not entered:
                    continue
            for k in offsets:
                norm=(q-2*k*p-k*k*oldq)*(-1 if i%2==0 else 1)
                a,b=x+k*xm,y+k*ym
                assert a*a-self.d*b*b==r*norm
                yield i,norm,p+k*oldq,(a,b,1)
            accepted+=1
            if accepted==limit:
                return
        raise ArithmeticError('failed to reach the requested neighborhood')


class ExactAudit:
    def __init__(self,n):
        self.n=n
        self.groups={}
        self.counts=Counter()
        self.examples=[]
        self.factors=set()

    def check_gcd(self,v):
        g=gcd(self.n,v)
        if 1<g<self.n:
            self.factors.add(g)

    def submit(self,F,c,small,row):
        signed,div=squarefree(small)
        x,y,h=F.divide(row,div)
        assert x*x-F.d*y*y==signed*c*h*h and gcd(h,self.n)==1
        if x<0:
            x,y=-x,-y
        rep=(F.m if y else 0,x,abs(y),h)
        orientation=1 if y<0 else 2
        self.counts['rows']+=1
        self.counts['irrational_rows']+=int(y!=0)
        if c not in self.groups:
            self.groups[c]=(signed,{rep:orientation})
        else:
            old_signed,seen=self.groups[c]
            assert old_signed==signed
            if rep not in seen and len(self.examples)<5:
                self.examples.append(dict(c=str(c),field=F.m,coordinate_bits=x.bit_length(),
                                          denominator_bits=h.bit_length()))
            seen[rep]=seen.get(rep,0)|orientation
        return signed,(x,y,h)

    def report(self,sizes):
        return dict(rows=self.counts['rows'],by_source=sizes,irrational_rows=self.counts['irrational_rows'],
                    distinct_residuals=len(self.groups),
                    residuals_with_inequivalent_exact_elements=sum(len(t)>1 for _,t in self.groups.values()),
                    residuals_with_both_conjugates_after_fixing_scalar_sign=sum(
                        any(s==3 for s in t.values()) for _,t in self.groups.values()),
                    differing_examples=self.examples,unit_group_exact=list(self.groups[1][1].keys()),
                    proper_factors=sorted(map(str,self.factors)))


if __name__=='__main__':
    print(json.dumps(run(ExactField,ExactAudit),indent=2))
