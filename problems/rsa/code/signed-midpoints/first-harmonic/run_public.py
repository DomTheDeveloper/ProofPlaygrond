"""Create predictions from products only. This module has no answer-key input."""
import argparse
import json
from math import isqrt
from pathlib import Path
from time import perf_counter
import subprocess
from bounds import certificate, feasible, interval_reading, score, SCALE, EPS


def direction(n,lo,hi):
    a,b=feasible(n);cut=(a+b)//2
    if hi<cut:return 'left'
    if lo>cut:return 'right'
    return 'undecided'


def bounds_run(n):
    r=certificate(n); lo,hi=map(int,[r['row_low'],r['row_high']]); r['direction']=direction(n,lo,hi)
    return r


def blocks_run(n,options):
    args=[str(options.exe),str(options.degree),str(options.maxblocks)]
    t=perf_counter();proc=subprocess.run(args,input=str(n)+'\n',text=True,capture_output=True,check=False)
    if proc.returncode!=0:
        reason=proc.stderr.strip()
        if reason not in ['block budget exceeded','interval exceeds the run budget']:
            raise RuntimeError(reason)
        return {'completed':False,'reason':reason}
    raw=json.loads(proc.stdout);lo,hi=int(raw.pop('low')),int(raw.pop('high'))
    out=certificate(n,lo,hi)
    if not out['within_tolerance']:raise ArithmeticError('Insufficient block resolution')
    out.update(raw);out['completed']=True;out['direction']=direction(n,lo,hi)
    out['wall_seconds']=perf_counter()-t
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['bounds','blocks']);p.add_argument('products',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--exe',type=Path);p.add_argument('--degree',type=int,default=131072);p.add_argument('--maxblocks',type=int,default=6000000)
    args=p.parse_args(); products=json.loads(args.products.read_text());result={};start=perf_counter()
    for key,raw in products.items():
        value=int(raw)
        result[key]=bounds_run(value) if args.mode=='bounds' else blocks_run(value,args)
    args.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(args.products.stem,len(products),'certified',sum(v.get('within_tolerance',False) for v in result.values()),'seconds',round(perf_counter()-start,3),flush=True)
