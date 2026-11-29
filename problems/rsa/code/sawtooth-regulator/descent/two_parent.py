"""Force two inherited cofactor roots by CRT, reduce the resulting ideal, and audit the rows."""
import argparse
from collections import Counter
from itertools import combinations
import json
from math import gcd

from cofactor_audit import HERE, audit_groups, square_normalize
from descent import Field, rough_part


def descendants(field,parent,root,positions):
    d,n = field.d,field.n
    p,q = -root,parent
    # Track the real convergents by independent numerator/denominator recurrences.
    um,un,vm,vn = 0,1,1,0
    entered = False
    count = 0
    for index in range(10000+positions):
        # If q<0, the irrational numerator lies just below its integer ceiling.
        a = (field.root+p+int(q<0))//q
        um,un = un,(a*un+um)%n
        vm,vn = vn,(a*vn+vm)%n
        old_q = q
        p = a*q-p
        q,rem = divmod(d-p*p,old_q)
        assert rem==0 and q!=0
        if not entered:
            entered = 0<p<=field.root and 0<q<=2*field.root
        if not entered:
            continue
        for k in (0,2,-2):
            value = q-2*k*p-k*k*old_q
            assert value and ((p+k*old_q)**2-d)%abs(value)==0
            x = (parent*(un+k*um)+root*(vn+k*vm)) % n
            value *= -1 if index%2==0 else 1
            assert (x*x-parent*value)%n==0
            yield index-count,x,value,p+k*old_q
        count += 1
        if count==positions:
            return
    raise ArithmeticError("continued fraction did not reach the reduced range")


def experiment(n,executable,anchors=10,positions=128,pool=None):
    groups,multiplicities,root_cache = pool if pool is not None else ({},Counter(),{})
    common_inputs = 0
    direct = set()
    per_field = {}
    for m in (1,29):
        field = Field(n,m,6500)
        data = json.loads((HERE/f'deep-2048-m{m}.json').read_text())
        roots = [p['edges'][0] for p in data['paths'][:anchors]]
        parent_sizes,first_hits,warmups = [],[],[]
        seen_rows = 0
        for left,right in combinations(roots,2):
            r1,r2 = left['child'],right['child']
            if gcd(r1,r2)!=1:
                common_inputs += 1
                continue
            s1,s2 = left['child_root'],right['child_root']
            parent = r1*r2
            small = left['sign']*left['small']*right['sign']*right['small']
            z0 = left['x_mod_n']*right['x_mod_n']*pow(parent,-1,n)%n
            for orientation in (-1,1):
                root = s1+r1*((orientation*s2-s1)*pow(r1,-1,r2)%r2)
                assert (root*root-field.d)%parent==0
                best = None
                for warmup,x,value,child_root in descendants(field,parent,root,positions):
                    common = gcd(value,n)
                    if 1<common<n:
                        direct.add(common)
                    if common!=1:
                        continue
                    child = rough_part(abs(value),field.base)
                    signed = small*(value//child)
                    z = x*z0 % n
                    assert (z*z-signed*child)%n==0
                    sf,normalized = square_normalize(signed,z,field.primes,n)
                    assert (normalized**2-sf*child)%n==0
                    groups.setdefault(child,set()).add((sf,normalized))
                    if pool is not None:
                        root_cache.setdefault((m,child),(child_root%child,sf,normalized))
                    multiplicities[child] += 1
                    seen_rows += 1
                    if best is None or child<best:
                        best = child
                first_hits.append(best.bit_length())
                parent_sizes.append(parent.bit_length())
                warmups.append(warmup)
        per_field[m] = dict(oriented_targets=len(first_hits),rows=seen_rows,parent_bit_range=[min(parent_sizes),max(parent_sizes)],
                        smallest_child_per_target_bit_range=[min(first_hits),max(first_hits)],
                        warmup_position_range=[min(warmups),max(warmups)],total_warmup_positions=sum(warmups))
    summary = dict(n=str(n),bound=6500,anchors_per_field=anchors,positions=positions,offsets=[0,2,-2],
                   pairs_skipped_for_shared_cofactor=common_inputs,fields=per_field,direct_factors=sorted(direct))
    if pool is None:
        summary.update(audit_groups(n,groups,multiplicities,executable))
    return summary


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gmp',help='path to compiled batch_gcd.cpp, optional')
    args = parser.parse_args()
    n = int(json.loads((HERE/'inputs.json').read_text())['number15'])
    print(json.dumps(experiment(n,args.gmp),indent=2))
