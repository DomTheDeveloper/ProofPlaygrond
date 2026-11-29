"""Check cross-field cofactor incidence and prove when a finite relation pool is exhausted."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess

from descent import Field

HERE = Path(__file__).resolve().parent


def square_normalize(a,z,primes,n):
    signed = 1 if a>0 else -1
    a = abs(a)
    root = 1
    for p in primes:
        if a==1:
            break
        k = 0
        while a%p==0:
            a //= p
            k += 1
        if k%2:
            signed *= p
        root *= p**(k//2)
    assert a==1
    z = z*pow(root,-1,n)%n
    return signed,min(z,n-z)


def batch_gcd(values,executable):
    if not values:
        return []
    if executable:
        text = ''.join(f'{v}\n' for v in values)
        proc = subprocess.run([executable],input=text,text=True,capture_output=True,check=True)
        result = list(map(int,proc.stdout.split()))
        assert len(result)==len(values)
        return result
    tree = [values]
    while len(tree[-1])>1:
        row = tree[-1]
        tree.append([row[i]*(row[i+1] if i+1<len(row) else 1) for i in range(0,len(row),2)])
    residues = tree[-1]
    for row in reversed(tree[:-1]):
        residues = [residues[i//2]%(v*v) for i,v in enumerate(row)]
    return [gcd(v,r//v) for v,r in zip(values,residues)]


def nonshared_part(c,shared):
    while True:
        common = gcd(c,shared)
        if common==1:
            return c
        c //= common


def audit_groups(n,groups,multiplicity,executable,unshared_parts=None):
    values = sorted(c for c in groups if c>1)
    gcds = batch_gcd(values,executable)
    digest = sha256()
    square_private = []
    with_shared = 0
    smallest_private = n.bit_length()*2
    for c,g in zip(values,gcds):
        assert c%g==0
        with_shared += int(g>1)
        unshared = nonshared_part(c,g)
        if unshared_parts is not None:
            unshared_parts[c] = unshared
        smallest_private = min(smallest_private,unshared.bit_length())
        digest.update(f'{c},{g},{unshared}\n'.encode())
        if isqrt(unshared)**2 == unshared:
            square_private.append(c)
    remaining = square_private[:]
    counts_by_round = [len(values),len(remaining)]
    while remaining and counts_by_round[-1] < counts_by_round[-2]:
        next_round = []
        for c,g in zip(remaining,batch_gcd(remaining,executable)):
            unmatched = nonshared_part(c,g)
            if isqrt(unmatched)**2 == unmatched:
                next_round.append(c)
        counts_by_round.append(len(next_round))
        remaining = next_round
    multiple = {str(c):len(rows) for c,rows in groups.items() if len(rows)>1}
    units = sorted(groups.get(1,set()))
    direct = {gcd(z-1,n) for sf,z in units if sf==1}
    direct = {f for f in direct if 1<f<n}
    return dict(atomic_rows=sum(multiplicity.values()),
                distinct_nonunit_cofactors=len(values),unit_cofactor_rows=multiplicity[1],
                repeated_cofactor_groups=sum(v>1 for v in multiplicity.values()),
                cofactors_with_shared_factors=with_shared,minimum_unshared_bits=smallest_private,
                square_unshared_cofactors=list(map(str,square_private)),
                remaining_cofactors_by_parity_round=counts_by_round,
                surviving_cofactors=list(map(str,remaining)),
                groups_with_multiple_normalized_rows=multiple,cofactor_gcd_private_sha256=digest.hexdigest(),
                unit_signatures=units,all_dependencies_trivial=(not remaining and not multiple and not direct),
                factors_from_unit_rows=sorted(direct))


def audit(n,executable,positions=512,anchors=12,pool=None):
    bound = 6500
    groups,multiplicity,root_cache = pool if pool is not None else ({},Counter(),{})
    sample_sizes = {}
    direct = set()
    for m in [1,29]:
        field = Field(n,m,bound)
        top_run = json.loads((HERE/f'deep-2048-m{m}.json').read_text())
        count = 0
        for path in top_run['paths'][:anchors]:
            anchor = path['edges'][0]
            r,s = anchor['child'],anchor['child_root']
            first_z = anchor['x_mod_n']*pow(r,-1,n)%n
            first_small = anchor['sign']*anchor['small']
            for e in field.offset_edges(r,s,positions,(0,2,-2)):
                c = e.child
                z = first_z*e.x_mod_n%n
                signed = first_small*e.small*e.sign
                assert (z*z-signed*c)%n==0
                sf,normalized = square_normalize(signed,z,field.primes,n)
                assert (normalized**2-sf*c)%n==0
                groups.setdefault(c,set()).add((sf,normalized))
                if pool is not None:
                    root_cache.setdefault((m,c),(e.child_root,sf,normalized))
                multiplicity[c] += 1
                count += 1
        sample_sizes[m] = count
        if field.direct_factor:
            direct.add(field.direct_factor)
    summary = dict(n=str(n),bound=bound,per_field_anchors=anchors,positions=positions,
                   offsets=[0,2,-2],field_accepted_counts=sample_sizes,direct_factors=sorted(direct))
    if pool is None:
        summary.update(audit_groups(n,groups,multiplicity,executable))
    return summary


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gmp',help='path to compiled batch_gcd.cpp, optional')
    args = parser.parse_args()
    n = int(json.loads((HERE/'inputs.json').read_text())['number15'])
    print(json.dumps(audit(n,args.gmp),indent=2))
