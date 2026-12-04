"""Offline verification of the general sieve's benchmark certificates and bounds."""
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
import json

from orbit_analysis import floor_log2
from orbit_sieve import coordinates
from batch_sieve import split_stream

ROOT = Path(__file__).resolve().parent

def records(name):
    return json.loads((ROOT/(name+".json")).read_text())

def num(value):
    return int(value,0) if isinstance(value,str) else value

def fraction(record):
    value=Fraction(num(record["numerator"]),num(record["denominator"]))
    assert floor_log2(value)==record["floor_log2"]
    return value

def main():
    controls=records('orbit_controls')
    native=records('orbit_benchmarks')
    generated=records('divisor_balanced')+records('divisor_extension')
    all_ns=[num(x['N_hex']) for x in generated]+[num(x['N']) for x in controls]+[num(x['N']) for x in native]
    projected=records('projected_results')
    for n,row in zip(all_ns,projected,strict=True):
        a=row["result"]
        u,v,g=(int(row[key],16) for key in ("u_hex","v_hex","g_hex"))
        assert gcd(u,v)==1 and (g*u+1)*(g*v+1)==n
        width=isqrt(u-1)+1
        assert width==int(row["sufficient_width_hex"],16)
        if a["status"]=="factored":
            assert sorted(map(num,a["factors"]))==[g*u+1,g*v+1]
            if a["source"]=="projected_orders":
                b=pow(num(a['base']),n-1,n)
                assert b==num(a["projected_base"]) and b!=1
                assert (pow(b,num(a["exponent"]),n)-1)%n==num(a['residue'])
                factor=gcd(n,num(a['residue']))
            else: factor=gcd(num(a["base"]),n)
            decoded=coordinates(n,factor)
            assert all(list(map(num,a[k]))==decoded[k] for k in ('green','orange','factors'))
        else:
            assert a["status"]=="bounded_miss" and a['rounds'][-1]['width']<width

    for row in native:
        q,p=row["expected"];n=num(row["N"])
        assert q*p==n and row['status']=='factored'
        shot=row['attempts'][-1]
        if shot['source']=='power_difference':
            f=gcd(pow(num(shot['base']),num(shot['exponent']),n)-1,n)
        else: f=gcd(num(shot['base']),n)
        assert f in (p,q)
    b=records('block_72')[0]
    d,num_n=b["giant"]-b["baby"],num(b['N'])
    assert d==b['witness'] and gcd(d,num_n)==b['factor'] and b['factor']*b['cofactor']==num_n
    for control,row in zip(controls,records('orbit_law_results')['rows'],strict=True):
        q,p=sorted(map(num,control['labels']))
        g=gcd(q-1,p-1)
        assert fraction(row['full_window_miss_upper'])==Fraction(g*g,2*(p-1)*(q-1))
        assert 0<=fraction(row['bounded_success'])<=1
        assert 0<=fraction(row['preconditioned_success'])<=1
    return dict(complete_power_instances=len(native),projected_records=len(projected),
                bounded_control_laws=len(controls),full_block_72='verified',
                sample_one_sided=split_stream(77,[14,2])["factors"])

if __name__=="__main__":
    print(json.dumps(main(),indent=2))
