"""Search complete integer-offset pencils of real quadratic norm forms."""
from math import gcd,isqrt
from time import perf_counter


def offsets(d,b,c):
    """All k that can satisfy A+2Bk+Ck² | 2(B+Ck), where B²-AC=d."""
    h = abs(c)
    square = d+h*h
    t = isqrt(square)
    lo = t+int(t*t!=square)-h
    hi = t+h
    # Work with positive h and convert back if the pencil has negative C.
    direction = 1 if c>0 else -1
    result = []
    for lower,upper in ((lo,hi),(-hi,-lo)):
        first = -((b-lower)//h)
        last = (upper-b)//h
        result.extend(direction*j for j in range(first,last+1))
    if b%h==0:
        result.append(-b//c)
    return result


def next_state(d,root,p,q):
    digit = (root+p)//q
    p = digit*q-p
    return p,(d-p*p)//q


def reduced_square(d,root,p,q):
    """Compose (q,p+sqrt(d)) with itself, divide content, then reduce."""
    g = gcd(q,2*p)
    # e*q + f*2p = g. The primitive product has modulus (q/g)^2.
    h = q//g
    f = pow((2*p)//g,-1,h) if h>1 else 0
    newq = h*h
    newp = (p+h*f*((d-p*p)//q))%newq
    p,q = newp,newq
    assert (d-p*p)%q==0
    while q>root:
        z = (-p)%q
        if 2*z>q:
            z -= q
        q2,rem = divmod(d-z*z,q)
        assert rem==0 and q2
        p,q = z,abs(q2)
    p = root-(root-p)%q
    assert (d-p*p)%q==0
    return p,q


def path_bits(n,large):
    lo,hi = isqrt(n)+1,(1<<1024)-1
    assert lo<=large<=hi
    bits=[]
    while lo<hi:
        mid=(lo+hi)//2
        if large<=mid:
            bits.append('0')
            hi=mid
        else:
            bits.append('1')
            lo=mid+1
    assert lo==large
    return ''.join(bits)


def principal_witness(n,m,index,k):
    d = n*m
    sq = isqrt(d)
    p,q = 0,1
    hm,h,vm,v = 0,1,1,0
    for _ in range(index+1):
        digit = (sq+p)//q
        hm,h = h,digit*h+hm
        vm,v = v,digit*v+vm
        p,q = next_state(d,sq,p,q)
    b,a = h+k*hm,v+k*vm
    if a<0:
        b,a = -b,-a
    e = b*b-d*a*a
    assert gcd(a,b)==1 and (2*b)%e==0
    x,y = (b*b+d*a*a)//e,(2*a*b)//e
    assert x*x-d*y*y==1
    g = gcd(b,n)
    assert 1<g<n and gcd(x+1,n)==g
    return dict(a=str(a),b=str(b),e=str(e),x=str(x),y=str(y),factor=str(g),other=str(n//g))


def scan(n,m,start,count,principal=False):
    begin = perf_counter()
    d=n*m
    sq=isqrt(d)
    p,q=start
    tested=hits=positions=max_offsets=0
    trivial=[]
    for i in range(count):
        b,newq=next_state(d,sq,p,q)
        a,c=-newq,q
        ks=offsets(d,b,c)
        if len(ks)>7:
            raise ArithmeticError("offset bound exceeded")
        max_offsets=max(max_offsets,len(ks))
        positions+=1
        for k in ks:
            tested+=1
            w=b+c*k
            e=a+k*(2*b+c*k)
            if (2*w)%e:
                continue
            hits+=1
            g=gcd(e,n)
            if 1<g<n:
                cert=dict(index=i,k=k,A=str(a),B=str(b),C=str(c),e=str(e),
                          gcd=str(g),other=str(n//g))
                if principal:
                    cert['unit']=principal_witness(n,m,i,k)
                    assert int(cert['unit']['factor'])==g
                return dict(positions=positions,candidates=tested,integral=hits,max_candidates=max_offsets,
                            factor=cert,trivial_examples=trivial,seconds=perf_counter()-begin)
            if len(trivial)<2:
                trivial.append(dict(index=i,k=str(k),gcd=str(g)))
        p,q=b,newq
    return dict(positions=positions,candidates=tested,integral=hits,max_candidates=max_offsets,
                factor=None,trivial_examples=trivial,seconds=perf_counter()-begin)


def starts(n,m,count):
    d=n*m
    sq=isqrt(d)
    p,q=0,1
    for _ in range(37):
        p,q=next_state(d,sq,p,q)
    produced=[]
    for i in range(1,count+1):
        p,q=reduced_square(d,sq,p,q)
        # An exact, fixed perturbation on the principal cycle.
        for _ in range(3+i%7):
            p,q=next_state(d,sq,p,q)
        produced.append((p,q))
    return produced
