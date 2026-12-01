"""Independent closed forms, direct finite sets, and selected full grid checks."""
import importlib.util
import json
import hashlib
from pathlib import Path
from math import prod, gcd, log2
from itertools import product
import argparse


def odd_ind(n,p,e):
    if pow(n%p,(p-1)//2,p) != 1:
        return p**(e-1)*(p-1)//2
    return (p**(e-1)*(p-3)//2 + 2
            + (p-1)*sum(p**(e-2*j-1) for j in range(1,(e-1)//2+1)))


def two_ind(n,e):
    if e<=2:
        return 1
    r=n%8
    if r in (3,7):
        return 2**(e-3)
    if r==5:
        return 2 if e<=4 else 2**(e-4)
    if e<=4:
        return 2
    return (2**(e-4)+8+2*(e%2))//3


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
    parser.add_argument('--output',type=Path,default=Path(__file__).resolve().parents[2]/'artifacts/missing-sum-extraction/reviews/independent_count_review.json')
    args=parser.parse_args()
    root=args.repo/'problems/rsa'
    source_file=root/'code/missing-sum-extraction/direct_counts.py'
    spec=importlib.util.spec_from_file_location('dc',source_file)
    dc=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(dc)
    report=dict(additional_odd_rows=0,additional_dyadic_rows=0,
                model_products=0,grid_choices_checked=0)
    for p,e in [(3,6),(5,5),(7,4),(11,3),(17,2),(97,2)]:
        m=p**e
        qr={x*x%m for x in range(m)}
        for n in sorted({1,2,3,5,7,m-1,m-2,m//2,123%m}):
            if gcd(n,p)!=1:
                continue
            actual=sum((s*s-4*n)%m in qr for s in range(m))
            assert actual==dc.odd_power_count(n,p,e)==odd_ind(n,p,e), (p,e,n,actual)
            report['additional_odd_rows']+=1
    for e in range(11,17):
        m=1<<e
        units=[(x,pow(x,-1,m)) for x in range(1,m,2)]
        for n in (1,3,5,7,9,11,13,15):
            actual=len({(x+n*inv)%m for x,inv in units})
            assert actual==dc.dyadic_count(n,e)==two_ind(n,e), (e,n,actual)
            report['additional_dyadic_rows']+=1
    artifact=root/'artifacts/missing-sum-extraction/direct-counts.json'
    data=json.loads(artifact.read_text())
    for row in data['rows']:
        n,W=int(row['N']),int(row['width'])
        for model in row['models'].values():
            fs=model['factorization']
            M=prod(p**e for p,e in fs)
            C=prod(two_ind(n,e) if p==2 else odd_ind(n,p,e) for p,e in fs)
            assert str(M)==model['modulus'] and str(C)==model['classes']
            assert int(model['translated_interval_mean_numerator'])==W*C
            assert int(model['translated_interval_mean_denominator'])==M
            assert abs(log2(C)-model['log2_classes'])<1e-12
            assert M>W
            report['model_products']+=1
        if row['label'] in ('RSA-280','RSA-2048'):
            best=None
            primes=dc.primes_through(10000)
            for e2,e3,e5,e7 in product(range(2,17),range(1,7),range(1,5),range(1,3)):
                fs=[(2,e2),(3,e3),(5,e5),(7,e7)]
                M=prod(p**e for p,e in fs)
                for p in primes[3:]:
                    if M>W:
                        break
                    fs.append((p,1))
                    M*=p
                C=prod(two_ind(n,e) if p==2 else odd_ind(n,p,e) for p,e in fs)
                if best is None or (C,M)<best[:2]:
                    best=(C,M,fs)
                report['grid_choices_checked']+=1
            published=row['models']['best_in_declared_prime_power_grid']
            assert best[:2]==(int(published['classes']),int(published['modulus'])), row['label']
    report.update(source_sha256=hashlib.sha256(source_file.read_bytes()).hexdigest(),
                  artifact_sha256=hashlib.sha256(artifact.read_bytes()).hexdigest(),status='passed')
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
