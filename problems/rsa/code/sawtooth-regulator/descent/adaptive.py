"""Audit the joint pool, target the unmatched parts of actual rows, and audit the enlarged pool."""
import argparse
from collections import Counter
import json
from math import gcd

from cofactor_audit import HERE, audit, audit_groups, square_normalize
from descent import Field
from two_parent import experiment


def run(n,executable,targets=12,positions=256):
    groups,counts,root_cache = {},Counter(),{}
    pool = groups,counts,root_cache
    first = audit(n,executable,pool=pool)
    second = experiment(n,executable,pool=pool)
    direct = set(first['direct_factors']+second['direct_factors'])
    unshared = {}
    before = audit_groups(n,groups,counts,executable,unshared)
    details = {}
    for m in (1,29):
        field = Field(n,m,6500)
        candidates = sorted((-(c//unshared[c]).bit_length(), unshared[c], c)
                            for field_id,c in root_cache if field_id==m and c in unshared
                            and 1<unshared[c]<min(c,2*field.root))
        chosen = []
        child_sizes = []
        row_count = 0
        short_hits = equal_shared = trivial_short = 0
        min_nonunit_residual = None
        for _,u,c in candidates:
            if len(chosen)==targets:
                break
            root,sf,z0 = root_cache[m,c]
            t = c//u
            assert gcd(t,u)==1 and (z0**2-sf*t*u)%n==0
            branch_min = None
            for e in field.offset_edges(u,root%u,positions,(0,2,-2)):
                shared = gcd(e.child,t)
                remaining = (e.child//shared)*(t//shared)
                signed,z = square_normalize(sf*e.small*e.sign,z0*e.x_mod_n*
                                            pow(u*shared,-1,n)%n,field.primes,n)
                assert (z*z-signed*remaining)%n==0
                if remaining>1:
                    if min_nonunit_residual is None or remaining<min_nonunit_residual:
                        min_nonunit_residual = remaining
                if e.child.bit_length()<=128:
                    short_hits += 1
                    equal_shared += int(e.child==t)
                    trivial_short += int(remaining==1 and signed==1 and z==1)
                groups.setdefault(remaining,set()).add((signed,z))
                counts[remaining] += 1
                branch_min = e.child if branch_min is None else min(branch_min,e.child)
                row_count += 1
            chosen.append(dict(original=str(c),unshared=str(u),shared=str(t)))
            child_sizes.append(branch_min.bit_length())
        if field.direct_factor:
            direct.add(field.direct_factor)
        details[m] = dict(targets=chosen,rows=row_count,min_child_bits=min(child_sizes),
                          largest_min_child_bits=max(child_sizes),child_at_most_128_bits=short_hits,
                          short_equal_carried=equal_shared,short_normalized_to_one=trivial_short,
                          smallest_nonunit_complete_residual_bits=min_nonunit_residual.bit_length())
    return dict(n=str(n),bound=6500,per_target_positions=positions,targets_per_field=targets,
                combined_before=before,adaptive=details,combined_after=audit_groups(n,groups,counts,executable),
                direct_factors=sorted(direct))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--gmp',help='path to compiled batch_gcd.cpp, optional')
    args = parser.parse_args()
    n = int(json.loads((HERE/'inputs.json').read_text())['number15'])
    print(json.dumps(run(n,args.gmp),indent=2))
