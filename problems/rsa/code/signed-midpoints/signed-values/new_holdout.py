"""Generate 512 separate 2048-bit products from new SHAKE labels, without outcome selection."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import shake_256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import json

ROOT=Path(__file__).resolve().parent


def main():
    seeds=[];i=0
    while len(seeds)<512:
        pair=[]
        for side in ("first","second"):
            value=int.from_bytes(shake_256(f"twisted-reading-confirmation-v1/{i}/{side}".encode()).digest(128),"big")
            pair.append(value | 1 | (1<<1023))
        i+=1
        if (pair[0]*pair[1]).bit_length()==2048:seeds.append(pair)
    with TemporaryDirectory() as td:
        exe=Path(td)/"next-prime"
        subprocess.run(["g++","-O2",str(ROOT/"prime_batch.cpp"),"-lgmpxx","-lgmp","-o",str(exe)],check=True)
        def generate(block):
            raw="\n".join(hex(v)[2:] for pair in block for v in pair)+"\n"
            output=subprocess.run([exe],input=raw,text=True,capture_output=True,check=True)
            vals=[int(s,16) for s in output.stdout.split()]
            return list(zip(vals[::2],vals[1::2]))
        with ThreadPoolExecutor(max_workers=4) as pool:
            blocks=list(pool.map(generate,[seeds[i:i+16] for i in range(0,len(seeds),16)]))
    products={};answers={};distinct=set()
    for block in blocks:
        for x,y in block:
            p,q=sorted((x,y),reverse=True);n=p*q
            assert p.bit_length()==q.bit_length()==1024 and n.bit_length()==2048 and q<p and p not in distinct and q not in distinct
            distinct.update((p,q))
            key=f"confirm-{len(products)+1:04d}";products[key]=str(n);answers[key]=[str(p),str(q)]
    for label,data in (("confirm-products",products),("confirm-answers",answers)):
        (ROOT/"data"/(label+".json")).write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(len(products),"new reproducible products")


if __name__=="__main__":
    main()
