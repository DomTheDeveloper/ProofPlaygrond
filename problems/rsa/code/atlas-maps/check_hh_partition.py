"""Independent finite review of production union hierarchy and enumeration."""
from dataclasses import dataclass
from math import prod
from pathlib import Path
from random import Random
from time import perf_counter
from types import SimpleNamespace
import hashlib
import json
import argparse
import platform
import resource
import sys

REPO=Path(__file__).resolve().parent
sys.path.insert(0,str(REPO))
from hh_partition import partition_plan
from hh_collision import _accepted_indices


def intervals_of(domain):
    out=[]
    for i in sorted(domain):
        if out and i==out[-1][1]:out[-1]=(out[-1][0],i+1)
        else:out.append((i,i+1))
    return out


def check(moduli,masks,start,stop,windows):
    idx=SimpleNamespace(flags={p:None for p in moduli})
    rows=[SimpleNamespace(N=1009,step=1,index=idx,tau=0,masks=tuple((p,bytes((v>>i)&1 for i in range(p))) for p,v in zip(moduli,vs))) for vs in masks]
    plans,H,proxy,stats=partition_plan(rows,start,stop,windows=windows)
    L=prod(moduli)
    keys=sorted(set(tuple((p,bytes((v>>i)&1 for i in range(p))) for p,v in zip(moduli,vs)) for vs in masks))
    bykey={key:[j for j,row in enumerate(rows) if row.masks==key] for key in keys}
    def all_costs(lo,hi):
        ids=[j for key in keys[lo:hi] for j in bykey[key]]
        domain={i for j in ids for i in range(*windows[j])}
        unions=[{r for j in ids for r in range(p) if masks[j][f]>>r&1} for f,p in enumerate(moduli)]
        S=prod(map(len,unions));W=len(domain)
        bound=0
        for a,b in intervals_of(domain):
            q,r=divmod(b-a,L);bound+=q*S+min(r,S)
        values={bound+min(S,W),W+min(1,W)}
        if hi-lo>1:
            mid=(lo+hi)//2
            values|={a+b for a in all_costs(lo,mid) for b in all_costs(mid,hi)}
        return values
    assert stats['declared_list_work_bound']==min(all_costs(0,len(keys)))
    actual=0;prep=0;memberships=[]
    for local,members,intervals,period,S,W in plans:
        domain={i for a,b in intervals for i in range(a,b)}
        expected={i for i in domain if all(mask[i%p] for p,mask in local)}
        emitted=list(_accepted_indices(local,intervals,period,S,W))
        assert len(emitted)==len(set(emitted)) and set(emitted)==expected
        actual+=len(emitted);prep+=min(S,W)
        for j,row,phase in members:
            assert phase==0
            memberships.append(j)
            allowed={i for i in range(*windows[j]) if all(mask[i%p] for p,mask in row.masks)}
            assert allowed<=expected
    assert sorted(memberships)==list(range(len(rows)))
    assert actual<=stats['candidate_upper_bound']<=stop-start
    assert prep==stats['enumeration_preparation_bound']
    union={i for w in windows for i in range(*w)}
    assert stats['declared_list_work_bound']<=len(union)+min(1,len(union))
    assert H<=max(0,stop-start-1)
    return actual


def main():
    parser=argparse.ArgumentParser();parser.add_argument("--output");args=parser.parse_args()
    rng=Random(723801);started=perf_counter();cases=0;babies=0
    for moduli in [(),(3,),(5,7),(3,5,7),(5,7,11)]:
        L=prod(moduli)
        for trial in range(50):
            count=rng.randint(1,9)
            masks=[tuple(rng.randrange(1<<p) for p in moduli) for _ in range(count)]
            if trial%3==0:masks+=masks[:2]
            start=rng.randrange(-2*L,2*L+1);J=rng.randrange(0,2*L+1)
            windows=[]
            for _ in masks:
                if trial%2==0:windows.append((start,start+J))
                else:
                    a=rng.randrange(start,start+J+1);b=rng.randrange(a,start+J+1);windows.append((a,b))
            babies+=check(moduli,masks,start,start+J,windows);cases+=1
    elapsed=perf_counter()-started
    cpu=next((line.split(':',1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')),None)
    report={'status':'all assertions passed','scope':'production planner versus exhaustive legal-cut costs and brute-force supports; no factoring benchmark',
            'cases':cases,'emitted_babies_checked':babies,'elapsed_seconds':elapsed,
            'files_sha256':{name:hashlib.sha256((REPO/name).read_bytes()).hexdigest() for name in ['hh_partition.py','hh_collision.py']},
            'hardware':{'cpu':cpu,'python':platform.python_version(),'platform':platform.platform()},
            'cost_record':{'T_build':0,'T_setup':0,'T_online':0,'T_verify_seconds':elapsed,'S_index_bytes':0,
                           'S_peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}}
    if args.output:
        Path(args.output).write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps({'status':report['status'],'cases':cases,'emitted_babies_checked':babies,'elapsed_seconds':elapsed,'output':args.output}))
    else:
        print(json.dumps(report,indent=2))
if __name__=='__main__':main()
