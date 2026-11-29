"""Replay the archived cofactor pool as actual quadratic elements, retaining one more N-adic digit."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import gcd,isqrt,prod
from pathlib import Path

HERE=Path(__file__).resolve().parent


def primes_to(b):
    sieve=bytearray([1])*(b+1)
    for p in range(2,isqrt(b)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(len(sieve[p*p::p]))
    return [p for p in range(2,b+1) if sieve[p]]


PRIMES=primes_to(6500)
BASE=prod(PRIMES)


def rough(v):
    v=abs(v)
    g=gcd(v,BASE)
    while g>1:
        v//=g
        g=gcd(v,g)
    return v


@lru_cache(maxsize=150000)
def squarefree(v):
    sign=1 if v>0 else -1
    v=abs(v)
    sq=1
    for p in PRIMES:
        if v==1:
            break
        k=0
        while v%p==0:
            v//=p
            k+=1
        if k%2:
            sign*=p
        sq*=p**(k//2)
    assert v==1
    return sign,sq


class QuadraticLift:
    # The scalar is kept modulo N². The second coordinate is only needed modulo N.
    def __init__(self,n,m):
        self.n,self.m,self.big,self.d=n,m,n*n,m*n
        self.root=isqrt(self.d)

    def multiply(self,one,two):
        x,y=one
        u,v=two
        return ((x*u+self.d*((y*v)%self.n))%self.big,
                ((x%self.n)*v+(u%self.n)*y)%self.n)

    def scale(self,row,k):
        return (row[0]*k%self.big,row[1]*(k%self.n)%self.n)

    def divide(self,row,divisor):
        return self.scale(row,pow(divisor,-1,self.big))

    def public_x(self,row):
        return row[0]%self.n

    def conjugate(self,row):
        return row[0],(-row[1])%self.n

    def edges(self,r,s,limit,offsets,*,reduce_first=False):
        p,q=-s,r
        xm,xn=s%self.big,r%self.big
        ym,yn=1,0
        entered=False
        generated=0
        seen=set()
        for index in range(10000+limit):
            if not reduce_first and (p,q) in seen:
                return
            if not reduce_first:
                seen.add((p,q))
            digit=(self.root+p+int(q<0))//q
            xm,xn=xn,(digit*xn+xm)%self.big
            ym,yn=yn,(digit*yn+ym)%self.n
            oldq=q
            p=digit*q-p
            q,rem=divmod(self.d-p*p,oldq)
            assert rem==0 and q
            if reduce_first:
                entered=entered or (0<p<=self.root and 0<q<=2*self.root)
                if not entered:
                    continue
            for k in offsets:
                norm=(q-2*k*p-k*k*oldq)*(-1 if index%2==0 else 1)
                row=((xn+k*xm)%self.big,(yn+k*ym)%self.n)
                assert (row[0]**2-self.d*row[1]**2-r*norm)%self.big==0
                yield index,norm,p+k*oldq,row
            generated+=1
            if generated==limit:
                return
        raise ArithmeticError('continued fraction did not enter the requested range')


class Audit:
    def __init__(self,n):
        self.n=n
        self.groups={}
        self.counts=Counter()
        self.factors=set()
        self.cross_roots=set()
        self.digest=sha256()

    def check_gcd(self,x):
        g=gcd(x,self.n)
        if 1<g<self.n:
            self.factors.add(g)
        return g

    def submit(self,field,c,small,row):
        n=self.n
        signed,div=squarefree(small)
        x,y=field.scale(row,pow(div,-1,field.big))
        z=x%n
        if z>n//2:
            x,y,z=(-x)%field.big,(-y)%n,n-z
        j=field.m*y*y%n
        assert (x*x-n*j-signed*c)%field.big==0
        self.counts['rows']+=1
        self.check_gcd(y)
        self.digest.update(f'{c},{field.m},{z},{x},{y}\n'.encode())
        digit=(x-z)//n
        key=(field.m,min(y,(-y)%n),digit)
        if c not in self.groups:
            self.groups[c]=(signed,z,{key})
        else:
            oldsf,oldz,old=self.groups[c]
            assert (signed,z)==(oldsf,oldz)
            if key not in old:
                for om,oy,od in old:
                    assert (field.m*y*y-om*oy*oy-2*z*(digit-od))%n==0
                    self.counts['distinct_pair_checks']+=1
                    self.check_gcd(digit-od)
                    if om==field.m:
                        self.check_gcd(y-oy)
                        self.check_gcd(y+oy)
                    elif od==digit and y and gcd(y,n)==gcd(oy,n)==1:
                        yy,yt=(y,oy) if field.m==1 else (oy,y)
                        rt=yy*pow(yt,-1,n)%n
                        assert rt*rt%n==29
                        for rr in self.cross_roots:
                            self.check_gcd(rr-rt)
                            self.check_gcd(rr+rt)
                        self.cross_roots.add(min(rt,n-rt))
                old.add(key)
        return signed,(x,y)


def run(field_type=QuadraticLift,audit_type=Audit):
    n=int(json.loads((HERE/'target.json').read_text())['n'])
    tables=json.loads((HERE/'parents.json').read_text())
    audit=audit_type(n)
    cache={}
    atoms={}
    sizes={}
    for m in (1,29):
        F=field_type(n,m)
        table=tables[str(m)]
        wanted={int(x['original']) for x in table['targets']}
        seeds=table['seeds']
        anchors=[]
        by_index={e['index']:e for e in seeds}
        for i,norm,s0,row in F.edges(1,0,max(by_index)+1,(0,)):
            if i not in by_index:
                continue
            e=by_index[i]
            assert norm==e['sign']*e['small']*e['child'] and F.public_x(row)==e['x_mod_n']
            anchors.append((e,row))
        atoms[m]=anchors
        begin=audit.counts['rows']
        for e,initial in anchors:
            r,s=e['child'],e['child_root']
            anchor=F.divide(F.conjugate(initial),r)
            for i,norm,root,row in F.edges(r,s,512,(0,2,-2)):
                if gcd(norm,n)!=1:
                    audit.check_gcd(norm)
                    continue
                c=rough(norm)
                if gcd(c,r)!=1:
                    continue
                sig,elt=audit.submit(F,c,e['sign']*e['small']*(norm//c),F.multiply(anchor,row))
                if c in wanted:
                    cache.setdefault((m,c),(root%c,sig,elt))
        sizes[f'one-{m}']=audit.counts['rows']-begin
    for m in (1,29):
        F=field_type(n,m)
        wanted={int(x['original']) for x in tables[str(m)]['targets']}
        begin=audit.counts['rows']
        for (a,l),(b,h) in combinations(atoms[m][:10],2):
            r1,r2=a['child'],b['child']
            if gcd(r1,r2)!=1:
                continue
            r=r1*r2
            for orientation in (-1,1):
                s1,s2=a['child_root'],b['child_root']
                s=s1+r1*((orientation*s2-s1)*pow(r1,-1,r2)%r2)
                anchor=F.multiply(l,h if orientation==1 else F.conjugate(h))
                anchor=F.divide(F.conjugate(anchor),r)
                small=a['sign']*b['sign']*a['small']*b['small']
                for _,norm,root,row in F.edges(r,s,128,(0,2,-2),reduce_first=True):
                    if gcd(norm,n)!=1:
                        audit.check_gcd(norm)
                        continue
                    c=rough(norm)
                    sig,elt=audit.submit(F,c,small*(norm//c),F.multiply(anchor,row))
                    if c in wanted:
                        cache.setdefault((m,c),(root%c,sig,elt))
        sizes[f'two-{m}']=audit.counts['rows']-begin
    for m in (1,29):
        F=field_type(n,m)
        begin=audit.counts['rows']
        for item in tables[str(m)]['targets']:
            c,u,t=(int(item[k]) for k in ['original','unshared','shared'])
            assert c==u*t
            root,sf,anchor=cache[m,c]
            anchor=F.divide(F.conjugate(anchor),u)
            for _,norm,_,row in F.edges(u,root%u,256,(0,2,-2)):
                rem=rough(norm)
                if gcd(norm,n)!=1:
                    audit.check_gcd(norm)
                    continue
                if gcd(rem,u)!=1:
                    continue
                g=gcd(rem,t)
                remaining=(rem//g)*(t//g)
                elt=F.multiply(anchor,row)
                if g!=1:
                    elt=F.divide(elt,g)
                audit.submit(F,remaining,sf*(norm//rem),elt)
        sizes[f'adaptive-{m}']=audit.counts['rows']-begin
    groups=audit.groups
    assert audit.counts['rows']==124393 and len(groups)==99897
    if audit_type is not Audit:
        return audit.report(sizes)
    return dict(rows=audit.counts['rows'],by_source=sizes,distinct_residuals=len(groups),
                residuals_with_multiple_scalar_lifts=sum(len({x[2] for x in t})>1 for _,_,t in groups.values()),
                residuals_with_multiple_field_and_y_signatures=sum(len(t)>1 for _,_,t in groups.values()),
                distinct_signature_pair_checks=audit.counts['distinct_pair_checks'],
                cross_field_sqrt_29=sorted(map(str,audit.cross_roots)),proper_factors=sorted(map(str,audit.factors)),
                unit_group_signatures=[[m,str(y),str(d)] for m,y,d in sorted(groups[1][2])],
                replay_sha256=audit.digest.hexdigest())


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
