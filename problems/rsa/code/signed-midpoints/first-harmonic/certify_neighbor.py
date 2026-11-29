"""Shard the earlier exhaustive Euler-Jacobi prime-base test for one 2046-bit neighbor."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import json
import subprocess
import tempfile


def main():
    root=Path(__file__).resolve().parent;data=root/'data'; candidates=json.loads((data/'neighbors.json').read_text())
    rec=candidates[0];value=rec['odd_part'];chunks=8
    source=(root/'prime_grh.cpp').read_text().replace('int main() {','int main(int argc, char** argv) {\n    if (argc!=3) return 2;\n    unsigned long part=std::stoul(argv[1]),count=std::stoul(argv[2]),index=0;\n    if(!count || part>=count) return 2;').replace('if (!prime[p]) continue;','if (!prime[p]) continue;\n            if ((index++)%count != part) continue;')
    with tempfile.TemporaryDirectory() as temp:
        cpp=Path(temp)/'check.cpp';cpp.write_text(source);exe=Path(temp)/'check'
        subprocess.run(['g++','-std=c++17','-O3',str(cpp),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        def run(i):
            p=subprocess.run([exe,str(i),str(chunks)],input=value+'\n',text=True,capture_output=True,check=True);o=json.loads(p.stdout); assert o.pop('n')==value and o['composite_witness']==0;o['shard']=i;return o
        with ThreadPoolExecutor(max_workers=chunks) as pool:rows=list(pool.map(run,range(chunks)))
    bound=rows[0]['base_limit'];assert all(r['base_limit']==bound for r in rows)
    sieve=bytearray(b'\x01')*(bound+1);sieve[:2]=b'\0\0'
    from math import isqrt
    for i in range(2,isqrt(bound)+1):
        if sieve[i]:sieve[i*i::i]=bytes((bound-i*i)//i+1)
    total=sum(r['primes_tested'] for r in rows);assert total==sum(sieve)
    out={'case':rec['case'],'offset':rec['offset'],'v2':rec['v2'],'odd_part':value,'base_limit':bound,'prime_bases':total,'shards':rows};(data/'neighbor-primality.json').write_text(json.dumps(out,indent=2)+'\n');print(rec['case'],total,'prime bases verified')


if __name__=='__main__':main()
