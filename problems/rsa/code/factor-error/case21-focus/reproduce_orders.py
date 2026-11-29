"""Re-run both independent order calculations on case 21 and compare exact residues."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent


def main():
    n=json.loads((HERE.parent/'interval-study'/'cases.json').read_text())['21']['N']
    with TemporaryDirectory() as temp:
        programs={}
        for name in ('order_checks','check_orders'):
            binary=Path(temp)/name
            subprocess.run(['g++','-O3','-std=c++17',str(HERE/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
            programs[name]=binary
        for mode in ('minus','quadratic'):
            saved=json.loads((HERE/('order-'+mode+'.json')).read_text())
            first=json.loads(subprocess.check_output([str(programs['order_checks']),mode],input=str(n)+'\n',text=True))
            assert all(first[k]==v for k,v in saved.items() if k!='seconds')
            inputs='\n'.join([str(n),first['first_residue'],first['product_residue']])+'\n'
            second=json.loads(subprocess.check_output([str(programs['check_orders']),mode],input=inputs,text=True))
            assert second==json.loads((HERE/('verified-order-'+mode+'.json')).read_text())
            print(mode,'verified',second['stage_two_primes'],'primes in stage two',flush=True)


if __name__=='__main__':main()
