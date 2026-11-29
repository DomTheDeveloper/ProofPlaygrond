"""Screen only adjacent integers of the public holdout, with no factor data."""
import json
from pathlib import Path
import subprocess
import tempfile

if __name__=='__main__':
    root=Path(__file__).resolve().parent;d=root/'data';N=json.loads((d/'holdout-products.json').read_text())
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'neighbor';subprocess.run(['g++','-O3',str(root/'neighbor.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        s=subprocess.run([exe],input='\n'.join(f'{key} {n}' for key,n in N.items())+'\n',capture_output=True,text=True,check=True)
    rows=[]
    for line in s.stdout.splitlines():
        k,o,h,r=line.split();assert int(N[k])+int(o)==(1<<int(h))*int(r);rows.append({'case':k,'offset':int(o),'v2':int(h),'odd_part':r})
    (d/'neighbors.json').write_text(json.dumps(rows,indent=2)+'\n');print('matches',len(rows),'first',rows[0]['case'] if rows else None)
