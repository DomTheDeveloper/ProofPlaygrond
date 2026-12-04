from itertools import combinations, product
from math import gcd
from pathlib import Path
import json
from vector_collision import solve_vectors


def verify():
    total=hits=incidental=0
    for n in (6,10,15,21,35):
        values=list(product([0,1,2,3,5,6],repeat=2))
        for rows in combinations(values,3):
            out=solve_vectors(n,rows)
            want=any(1<gcd(n,*(x-y for x,y in zip(a,b)))<n for a,b in combinations(rows,2))
            assert (out['status']=='vector_pair')==want
            total+=1
            hits+=want
            incidental+=('incidental_scalar_factor' in out)
    return dict(checked=total,vector_discrepancies=hits,incidental_scalar_splits=incidental,
                example=solve_vectors(77,[(0,0),(14,21),(1,3)]),
                scalar_only_example=solve_vectors(77,[(0,0),(7,1)]))


if __name__=='__main__':
    data=verify();print(json.dumps(data,indent=2))
