"""Regenerate the optional primality receipts after the control factors are found."""
import json
from math import gcd
from pathlib import Path

from sympy import factorint

HERE = Path(__file__).resolve().parent
certs = {}


def certify(p):
    if p==2 or str(p) in certs:
        return
    factors = {int(q):int(e) for q,e in factorint(p-1).items()}
    for q in factors:
        certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in factors):
            certs[str(p)] = dict(witness=a,factors=factors)
            return
    raise ArithmeticError("no Lucas witness")


if __name__=='__main__':
    for file in sorted(HERE.glob('*.json')):
        if file.name=='prime-certificates.json':
            continue
        cert = json.loads(file.read_text()).get('certificate')
        if cert:
            for key in ['factor','other']:
                certify(cert[key])
    print(json.dumps(certs,indent=2,sort_keys=True))
