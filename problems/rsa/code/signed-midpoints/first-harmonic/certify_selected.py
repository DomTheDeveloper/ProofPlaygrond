"""Post-trial GRH-based primality checks for every factor behind a certified fresh reading."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import tempfile


def main():
    root=Path(__file__).parent.resolve();data=root/'data';chosen=json.loads((data/'selected-full-size.json').read_text());values=sorted({x for y in chosen.values() for x in y})
    with tempfile.TemporaryDirectory() as td:
        exe=Path(td)/'cert';subprocess.run(['g++','-O3','-std=c++17',str(root/'prime_grh.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        def check(value):
            proc=subprocess.run([exe],input=value+'\n',text=True,capture_output=True,check=True);x=json.loads(proc.stdout)
            assert x['n']==value and x['composite_witness']==0 and x['primes_tested']==42602 and x['base_limit']==514089
            return x
        with ThreadPoolExecutor(max_workers=4) as pool:rows=list(pool.map(check,values))
    (data/'selected-primality.json').write_text(json.dumps(rows,indent=2)+'\n');print(len(rows),'successful primality records')

if __name__=='__main__':main()
