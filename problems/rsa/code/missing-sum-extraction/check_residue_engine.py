"""Check compatibility with the subsequently merged Residue Engine reporter."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys
from time import perf_counter

HERE=Path(__file__).resolve().parent
RSA=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'atlas-maps'))
sys.path.insert(0,str(HERE.parent/'residue-lifts'))
from sum_extraction import crt_extract
from engine import SharedIndex, SplitCRT


def main():
    started=perf_counter()
    primes=(3,5,7,11,13,17,19,23)
    shared=SharedIndex.build((4,)+primes)
    data=json.loads((RSA/'artifacts/missing-sum-extraction/rsa-values.json').read_text())
    records=[]
    for label in ('280','2048'):
        n=int(data[label][0])
        lo=isqrt(4*n-1)+1
        hi=isqrt(9*n//2)
        reporter=SplitCRT.prepare(shared.prepare(n))
        for j in range(4):
            low=lo+(hi-lo-65535)*j//3
            high=low+65535
            values=list(reporter.candidates(low,high))
            answer=crt_extract(n,low,high,primes=primes,max_outputs=None,stop_on_factor=False)
            assert values==sorted(set(values))
            assert len(values)==answer['outputs']
            assert all(shared.prepare(n).accepts(s) for s in values)
            assert answer['pair'] is None
            records.append({'label':'RSA-'+label,'sum_interval':[str(low),str(high)],
                            'exact_common_candidate_count':len(values)})
    for n,low,high in ((10403,204,216),(47897,430,446)):
        values=list(SplitCRT.prepare(shared.prepare(n)).candidates(low,high))
        answer=crt_extract(n,low,high,primes=primes,max_outputs=None,stop_on_factor=False)
        assert len(values)==answer['outputs'] and answer['pair'] is not None
        assert sum(answer['pair']) in values
        records.append({'N':str(n),'sum_interval':[str(low),str(high)],
                        'exact_common_candidate_count':len(values),'pair':answer['pair']})
    result={'status':'passed','intervals':len(records),'records':records,
            'seconds':perf_counter()-started,'scope':'compatibility correctness checks, not a performance comparison',
            'upstream_commit':'0898d73',
            'source_sha256':{str(p.relative_to(RSA)):sha256(p.read_bytes()).hexdigest()
                             for p in (HERE.parent/'atlas-maps/sum_extraction.py',
                                       HERE.parent/'residue-lifts/engine.py')}}
    target=RSA/'artifacts/missing-sum-extraction/residue-engine-checks.json'
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':'passed','intervals':len(records),'seconds':result['seconds']}))


if __name__=='__main__':main()
