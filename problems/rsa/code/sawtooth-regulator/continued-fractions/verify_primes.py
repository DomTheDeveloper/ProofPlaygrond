"""Independently re-read all PARI ECPP chains and check their connection to each product."""
import json
from pathlib import Path
from cypari import pari

HERE=Path(__file__).resolve().parent

if __name__=='__main__':
    pari.allocatemem(128*1024*1024,1024*1024*1024,silent=True)
    count=0
    for file in sorted(HERE.glob('primes-*.json')):
        data=json.loads(file.read_text())
        factors=[]
        for proof in data['certificates'].values():
            assert int(pari(str(proof)).primecertisvalid())==1
            factors.append(proof[0][0] if isinstance(proof,list) else proof)
            count+=1
        assert factors[0]*factors[1]==int(data['n'])
    print(f'{count} ECPP certificates verified')
