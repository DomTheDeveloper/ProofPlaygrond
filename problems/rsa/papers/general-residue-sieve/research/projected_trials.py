"""Generated examples and independent checks of the instance-sensitive order bound."""
from pathlib import Path
from random import Random
from math import gcd, isqrt
import json
from projected_sieve import recover
from collision_sieve import compact

ROOT=Path(__file__).resolve().parent

def data(name):
    return json.loads((ROOT/(name+'.json')).read_text())


def run(n,p,q,cap,seed):
    q,p=sorted((p,q))
    assert n==p*q
    g=gcd(q-1,p-1)
    u,v=(q-1)//g,(p-1)//g
    answer=recover(n,cap,Random(seed))
    upper=isqrt(u-1)+1
    if upper <= cap:
        assert answer['status']=='factored'
    if answer['status']=='factored':
        assert answer['factors']==[q,p]
        if answer['source']=='projected_orders':
            assert answer['rounds'][-1]['width']<2*upper or upper==1
            assert pow(answer['base'],n-1,n)==answer['projected_base']
            assert pow(answer['projected_base'],answer['exponent'],n)-1==answer['residue']
    return dict(u_hex=hex(u),v_hex=hex(v),g_hex=hex(g),sufficient_width_hex=hex(upper),result=compact(answer))


if __name__=='__main__':
    output=[]
    for idx,row in enumerate(data('divisor_balanced')+data('divisor_extension')):
        factors=[(r['k']<<r['h'])+1 for r in row['certificates']]
        output.append(dict(cohort='certified_common_predecessor',bits=row['product_bits'],
                           **run(int(row['N_hex'],16),*factors,256,31871+idx)))
    for idx,row in enumerate(data('orbit_controls')):
        factors=[int(v,16) for v in row['labels']]
        output.append(dict(cohort='ordinary_bounded',bits=int(row['N'],16).bit_length(),
                           **run(int(row['N'],16),*factors,16,31871+idx)))
    for idx,row in enumerate(data('orbit_benchmarks')):
        n=int(row['N'])
        cap=isqrt(isqrt(n)-1)+1
        output.append(dict(cohort='ordinary_complete',bits=row['bits'],
                           **run(n,*row['expected'],cap,712817+idx)))
    (ROOT/'projected_results.json').write_text(json.dumps(output,indent=2)+'\n')
    for r in output:
        a=r['result']
        print(r['cohort'],r['bits'],a['status'],a['rounds'][-1]['width'] if a['rounds'] else 0,round(a['seconds'],4))
