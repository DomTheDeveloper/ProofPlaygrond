#!/usr/bin/env python3
"""Exhaust the bounded block-lift equations independently of Lean."""
from pathlib import Path
import hashlib
import json

RSA = Path(__file__).resolve().parents[2]
OUT = RSA / 'artifacts/reverse-route-scaling/arithmetic/block_lifts.json'


def main():
    rows = []
    prefixes = lifts = tests = affine_checks = 0
    for m in range(1, 5):
        M = 1 << m
        for d in range(5):
            D = 1 << d
            modulus = M * D
            local_prefixes = local_lifts = 0
            for target in range(modulus):
                for p in range(1, M, 2):
                    q = target * pow(p, -1, M) % M
                    found = {(u, v) for u in range(D) for v in range(D)
                             if ((p+M*u)*(q+M*v)-target) % modulus == 0}
                    expected = {(u, (target * pow(p+M*u, -1, modulus) % modulus)//M)
                                for u in range(D)}
                    assert found == expected
                    assert len(found) == D and len({u for u, _ in found}) == D
                    for u, v in found:
                        assert 0 <= p+M*u < modulus
                        assert 0 <= q+M*v < modulus
                    if m == d:
                        carry = (target-p*q)//M
                        assert target == p*q+M*carry
                        inverse = pow(p, -1, M)
                        assert all(v == inverse*(carry-q*u) % M for u,v in found)
                        affine_checks += D
                    prefixes += 1
                    local_prefixes += 1
                    lifts += D
                    local_lifts += D
                    tests += D*D
            rows.append(dict(prefix_bits=m,added_bits=d,prefix_cases=local_prefixes,
                             compatible_lifts=local_lifts,lifts_per_prefix=D))
    target,m,p = 221,3,1
    M=1<<m
    q=target*pow(p,-1,M)%M
    carry=(target-p*q)//M
    example=[]
    for u in range(M):
        v=pow(p,-1,M)*(carry-q*u)%M
        P,Q=p+M*u,q+M*v
        example.append(dict(u=u,v=v,P=P,Q=Q,product=P*Q,equals_target=P*Q==target))
    report=dict(public_byline='Dom the Developer',all_verified=True,
                scope='All targets and odd low prefixes for m=1..4,d=0..4.',
                prefix_cases=prefixes,compatible_lifts=lifts,
                candidate_block_pairs_tested=tests,doubling_formula_checks=affine_checks,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),rows=rows,
                toy_example=dict(target=target,old_precision_bits=m,supplied_p_prefix=p,
                                 derived_q_prefix=q,carry=carry,rows=example),
                limitation='These enumerate modular compatibility, without enforcing prime-factor bounds. The first operand prefix is supplied.')
    OUT.parent.mkdir(parents=True,exist_ok=True)
    OUT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['rows','toy_example']},indent=2))


if __name__ == '__main__':
    main()
