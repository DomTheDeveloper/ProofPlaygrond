"""Create reproducible, independent balanced products with separate answer data."""
from hashlib import shake_256
from pathlib import Path
from sympy import nextprime
import json

DATA=Path(__file__).resolve().parent/"data"


def main():
    inputs={};answers={};used=set()
    for bits,count in ((12,3),(16,4),(20,4),(24,4),(32,4),(40,3),(48,2),(52,1),
                       (56,1),(64,1),(72,1),(80,1),(84,1),(88,1)):
        k=bits//2; done=0;i=0
        while done<count:
            i+=1
            def one(side):
                raw=shake_256(f"signed-sawtooth-20261128/{bits}/{i}/{side}".encode()).digest((k+7)//8)
                v=int.from_bytes(raw,"big")% (1<<(k-1))+(1<<(k-1))
                return int(nextprime(v))
            p,q=sorted((one("a"),one("b")),reverse=True);n=p*q
            if p==q or n in used or p.bit_length()!=k or q.bit_length()!=k or n.bit_length()!=bits:
                continue
            done+=1;used.add(n)
            name=f"new-{bits:02d}-{done:02d}";inputs[name]=str(n);answers[name]=[str(p),str(q)]
    for name,v in (("small-inputs",inputs),("small-answers",answers)):
        (DATA/(name+".json")).write_text(json.dumps(v,indent=2)+"\n")
    print(len(inputs),"new products")


if __name__=="__main__":
    main()
