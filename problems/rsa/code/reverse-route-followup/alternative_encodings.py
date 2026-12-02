#!/usr/bin/env python3
"""Bounded exact tests of injective even factor-field encodings.

For n=4,5, replace q=2 by an even sentinel c whose successor is nonprime,
or by the order-aware top slot c=2^n-2; encode every odd prime q as q-1. This retains both factors in 2n data bits.
Known small pairs are used to compile the finite tables; no uniform efficient
product-to-factor construction is claimed.
"""
from pathlib import Path
import importlib.util
import json

HERE = Path(__file__).resolve().parent


def main():
    spec = importlib.util.spec_from_file_location('bounded_packing', HERE/'packing'/'pack_shortest.py')
    pack = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pack)
    output = HERE.parents[1]/'artifacts/reverse-route-followup/alternative_results'
    output.mkdir(exist_ok=True)
    summary=[]
    for n in (4,5):
        bound=1<<n
        ps=pack.primes(bound)
        for sentinel in range(0,bound,2):
            if sentinel+1 in ps and sentinel != bound-2:
                continue
            def encoded_domain(width, encoding, c=sentinel):
                b=1<<width
                primes=pack.primes(b)
                return [dict(p=p,q=q,root=p*q,target=b*p+(c if q==2 else q-1))
                        for q in primes for p in primes if p>q]
            pack.domain=encoded_domain
            pack.HERE=output/f'n{n}_sentinel{sentinel}'
            pack.HERE.mkdir(exist_ok=True)
            result=pack.solve(n,'separated',20)
            result['q2_sentinel']=sentinel
            pairs=encoded_domain(n,'separated')
            assert len({r['target'] for r in pairs})==len(pairs)
            assert not {r['root'] for r in pairs}&{r['target'] for r in pairs}
            assert all(0<=r['target']<1<<(2*n) for r in pairs)
            reserved={r[k] for r in pairs for k in ('root','target')}
            obstructions=[]
            for row in pairs:
                diff=row['root']^row['target']
                incoming=[row['target']^(1<<i) for i in range(2*n) if diff>>i&1]
                blocked=[v for v in incoming if v in reserved and v!=row['root']]
                if len(blocked)==len(incoming):
                    obstructions.append(dict(**row,last_neighbors=incoming))
            result['last_step_obstructions']=obstructions
            (pack.HERE/'result.json').write_text(json.dumps(result,indent=2)+'\n')
            summary.append({k:v for k,v in result.items() if k not in ('routes',)})
    (output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__=='__main__':
    main()
