"""Independent GMP checker, using a different group base and signed CRT offsets."""
from pathlib import Path
from time import perf_counter
import json
import subprocess

here=Path(__file__).resolve().parent
# This layout is a second decomposition of the same six periods.
LEFT=(3,11,13,23,29,31,43)
RIGHT=(5,7,17,19,37,41,256)
K,L=2,3


def check(n,left,right,k,l):
    rows=[str(n), ' '.join(map(str,(len(left),*left))),
          ' '.join(map(str,(len(right),*right))), f'{k} {l}']
    t0=perf_counter()
    result=subprocess.run([str(here/'verify_disjoint')],input='\n'.join(rows)+'\n',
                           text=True,capture_output=True,check=True)
    values={k:int(v) for k,v in (line.split() for line in result.stdout.splitlines())}
    values['seconds']=perf_counter()-t0
    return values


if __name__=='__main__':
    from sum_search import ceil_sqrt
    from math import prod
    # At index zero the full modulus values must match for these close primes.
    assert check(101*103,(8,),(5,),2,3)['common_fingerprints']>0
    n=int(json.loads((here.parent/'interval-study'/'cases.json').read_text())['21']['N'])
    results=check(n,LEFT,RIGHT,K,L)
    assert results['common_fingerprints']==0
    width=prod(LEFT)*prod(RIGHT)*(K*L-1)
    assert results['covered_H']==width
    anchor=ceil_sqrt(n)+width
    results['gap_at_least']=2*ceil_sqrt(anchor**2-n)
    (here/'independent-case21.json').write_text(json.dumps(results,indent=2)+'\n')
    print(results)
