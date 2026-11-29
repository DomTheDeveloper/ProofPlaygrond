"""Create portable PARI ECPP certificates for the two factors of a comparison input."""
import argparse
import json
from pathlib import Path

from cypari import pari

HERE=Path(__file__).resolve().parent


def prove(row):
    pari.allocatemem(128*1024*1024,1024*1024*1024,silent=True)
    out={}
    for tag in ('p','q'):
        number=int(row[tag])
        cert=pari(number).primecert()
        assert int(cert.primecertisvalid())==1
        parsed=json.loads(str(cert))
        assert (parsed if isinstance(parsed,int) else parsed[0][0])==number
        out[tag]=parsed
    return dict(label=row['label'],n=row['n'],version=str(pari('version()')),certificates=out)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('label')
    args=ap.parse_args()
    row=next(x for x in json.loads((HERE/'scoring.json').read_text()) if x['label']==args.label)
    print(json.dumps(prove(row),indent=2))
