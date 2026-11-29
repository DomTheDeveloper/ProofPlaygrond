"""Independently check saved paths, modular bases, final roots, and prime certificates."""
import json
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=None)
def reconstruct(n,d,r,s,index,k):
    # Recover the two numerators and denominators directly, independently of
    # the production shortcut x=P_next*y+Q_next*y_previous.
    p,q = -(s%r),r
    droot = isqrt(d)
    um,un,vm,vn = 0,1,1,0
    for _ in range(index+1):
        a = (droot+p)//q
        um,un = un,(a*un+um)%n
        vm,vn = vn,(a*vn+vm)%n
        old_q = q
        p = a*q-p
        q,rem = divmod(d-p*p,old_q)
        assert rem==0 and q>0
    x = (r*(un+k*um)+s*(vn+k*vm)) % n
    val = q-2*k*p-k*k*old_q
    signed_value = val*(-1 if index%2==0 else 1)
    return x,signed_value,p+k*old_q


def primes_up_to(b):
    values = []
    for candidate in range(2,b+1):
        if all(candidate%p for p in values if p*p<=candidate):
            values.append(candidate)
    return values


def validate_edge(e,n,d,base):
    r,s = e['parent'],e['parent_root']
    small,c = e['small'],e['child']
    assert (s*s-d)%r==0 and 0<=s<r
    assert gcd(c,base)==1 and gcd(c,r)==1
    stripped = small
    while stripped!=1:
        common = gcd(stripped,base)
        assert common>1
        stripped //= common
    x,value,child_root = reconstruct(n,d,r,s,e['index'],e.get('offset',0))
    assert x==e['x_mod_n'] and value==e['sign']*small*c
    assert (x*x-r*value)%n==0
    assert e['child_root']==child_root%c and (child_root**2-d)%c==0


def validate_path(path,n,d,base):
    assert (path[0]['parent'],path[0]['parent_root'])==(1,0)
    z = svalue = 1
    for i,e in enumerate(path):
        validate_edge(e,n,d,base)
        if i:
            previous = path[i-1]
            assert (e['parent'],e['parent_root'])==(previous['child'],previous['child_root'])
        z = z*e['x_mod_n']*pow(e['parent'],-1,n) % n
        svalue *= e['sign']*e['small']
    end = path[-1]
    assert (z*z-svalue*end['child'])%n==0
    return z,svalue,end['child'],end['child_root']


def check_receipt(data):
    n = int(data['n'])
    d = n*data['multiplier']
    ps = primes_up_to(data['bound'])
    base = prod(ps)
    for path in data['paths']:
        validate_path(path['edges'],n,d,base)
        assert path['bits']==[e['child'].bit_length() for e in path['edges']]
        assert all(b['child']<a['child'] for a,b in zip(path['edges'],path['edges'][1:]))
    pivots = set()
    for mask,z in data.get('squareclass_basis',[]):
        signed = (-1 if mask&1 else 1)*prod(p for i,p in enumerate(ps,1) if (mask>>i)&1)
        assert (z*z-signed)%n==0 and mask.bit_length() not in pivots
        pivots.add(mask.bit_length())
    if 'squareclass_basis' in data:
        assert len(pivots)==data['parity_rank']
    direct = data['direct_factor']
    if direct:
        assert 1<direct<n and n%direct==0
    cert = data['certificate']
    if cert is None:
        return
    z = total = 1
    for paths in cert['contributing_chains']:
        parts = [validate_path(path,n,d,base) for path in paths]
        if len(parts)==2:
            (_,_,c,root1),(_,_,ee,root2) = parts
            assert c==ee and ((root1-root2)%c==0 or (root1+root2)%c==0)
            z = z*pow(c,-1,n)%n
        else:
            assert len(parts)==1 and parts[0][2]==1
        for value,small,_,_ in parts:
            z = z*value % n
            total *= small
    assert total>0 and isqrt(total)**2==total
    final = z*pow(isqrt(total),-1,n)%n
    given = cert['square_root']
    assert final in (given,n-given) and given*given%n==1
    assert gcd(given-1,n)==cert['factor'] and 1<cert['factor']<n
    assert cert['factor']*cert['other']==n


def check_pratt(prime,certs,seen):
    if prime in seen:
        return
    assert prime>2
    cert = certs[str(prime)]
    factors = {int(q):e for q,e in cert['factors'].items()}
    for q,e in factors.items():
        assert e>0 and 2<=q<prime
        check_pratt(q,certs,seen)
    assert prod(q**e for q,e in factors.items())==prime-1
    a = cert['witness']
    assert pow(a,prime-1,prime)==1
    assert all(gcd(pow(a,(prime-1)//q,prime)-1,prime)==1 for q in factors)
    seen.add(prime)


if __name__=='__main__':
    primes = json.loads((HERE/'prime-certificates.json').read_text())
    seen = {2}
    runs = success = 0
    for file in sorted(HERE.glob('*.json')):
        data = json.loads(file.read_text())
        if 'paths' not in data:
            continue
        check_receipt(data)
        if data['certificate']:
            success += 1
            for key in ['factor','other']:
                check_pratt(data['certificate'][key],primes,seen)
        print('verified',file.name)
        runs += 1
    print(f'{runs} descent receipts, {success} factor certificates, {len(seen)} primes in the certificate trees')
