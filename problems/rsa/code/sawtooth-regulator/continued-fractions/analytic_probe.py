"""Navigate dyadically through an archived analytic hR enclosure and test exact local pencils."""
import argparse
from decimal import Decimal
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
from time import perf_counter

from infra_reference import dyadic_positions
from pencils import scan

HERE=Path(__file__).resolve().parent


def probe(which,half=64):
    archive=json.loads((HERE/'analytic-input.json').read_text())
    n=int(archive['n'])
    lower,upper=[int(Decimal(t)) for t in archive['hR_interval']]
    distance={'lower':lower,'center':isqrt(lower*upper),'upper':upper}[which]
    sq=isqrt(n)
    checks=positions=targets=integral=0
    first=last=sample=found=None
    digest=sha256()
    started=perf_counter()
    for j,infra,state,scaled in dyadic_positions(n,distance,1):
        if distance>>j<10_000_000:
            continue
        p,q=state.p,state.q
        for _ in range(half):
            prev_q=(n-p*p)//q
            p,q=((sq+p)//prev_q)*prev_q-p,prev_q
        result=scan(n,1,(p,q),2*half+1)
        targets+=1
        positions+=result['positions']
        checks+=result['candidates']
        integral+=result['integral']
        digest.update(f'{j},{state.p},{state.q},{state.lo},{state.hi}\n'.encode())
        if first is None: first=j
        last=j
        if j<=2:
            sample=dict(j=j,p=str(state.p),q=str(state.q),distance_lower_numerator=str(state.lo),
                        distance_upper_numerator=str(state.hi),scale=str(infra.scale))
        if result['factor']:
            found=dict(j=j,start=[str(p),str(q)],witness=result['factor'])
            break
    return dict(proposal=which,origin=str(distance),half_window=half,targets=targets,
                largest_j=first,smallest_j=last,positions=positions,candidates=checks,integral=integral,
                squarings=infra.squarings,reductions=infra.reductions,neighbors=infra.neighbor_calls,
                last_bracket_left=sample,states_sha256=digest.hexdigest(),
                factor=found,seconds=perf_counter()-started)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('proposal',choices=['lower','center','upper'])
    args=ap.parse_args()
    print(json.dumps(probe(args.proposal),indent=2))
