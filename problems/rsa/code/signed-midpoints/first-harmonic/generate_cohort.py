"""Make fixed, independent seed draws and keep answer data separate from product inputs."""
import argparse
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent


def candidate(k, cohort, index, side):
    material=f'first-reading-20261128/{cohort}/{k}/{index}/{side}'.encode()
    raw=hashlib.shake_256(material).digest((k+7)//8)
    return ((int.from_bytes(raw,'big')&((1<<k)-1))|(1<<(k-1))|1)


def generate(k,count,tag,executable,workers):
    seeds=[]; i=0
    while len(seeds)<count+8:
        x,y=(candidate(k,tag,i,s) for s in ('p','q'));i+=1
        if (x*y).bit_length()==2*k:
            seeds.append((x,y))
    def chunk(items):
        pre='\n'.join(format(x,'x') for pair in items for x in pair)+'\n'
        proc=subprocess.run([executable],input=pre,text=True,capture_output=True,check=True)
        output=[int(t,16) for t in proc.stdout.splitlines()];return list(zip(output[::2],output[1::2]))
    products={}; answers={}; seen=set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        pieces=list(pool.map(chunk,[seeds[i:i+24] for i in range(0,len(seeds),24)]))
    for part in pieces:
        for x,y in part:
            p,q=sorted((x,y),reverse=True)
            if p==q or p.bit_length()!=k or q.bit_length()!=k or p in seen or q in seen:continue
            if (p*q).bit_length()!=2*k:continue
            key=f'{tag}-{len(products)+1:05d}'
            products[key]=str(p*q); answers[key]=[str(p),str(q)];seen.update((p,q))
            if len(products)==count:return products,answers
    raise RuntimeError('Increase seed oversampling for this cohort')


def write(folder,name,value):
    (folder/(name+'.json')).write_text(json.dumps(value,separators=(',',':'))+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path);parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--small',action='store_true');args=parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'primes';subprocess.run(['g++','-O2',str(ROOT/'prime_batch.cpp'),'-o',str(exe),'-lgmpxx','-lgmp'],check=True)
        cohorts=[(1024,4096,'holdout')] if not args.small else [(k,6 if k<40 else 2,'bits'+str(2*k)) for k in [12,16,20,24,28,32,36,40,44,48]]
        for k,count,tag in cohorts:
            products,answers=generate(k,count,tag,exe,args.workers)
            write(args.directory,tag+'-products',products);write(args.directory,tag+'-answers',answers)
