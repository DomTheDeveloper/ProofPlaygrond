"""Post-trial primality verification of the newly generated factors under Dirichlet GRH."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    root=Path(__file__).resolve().parent
    answers={}
    for name in ['fresh','control']:
        answers.update(json.loads((root/'data'/(name+'-answers.json')).read_text()))
    values=sorted({s for pq in answers.values() for s in pq})
    with tempfile.TemporaryDirectory() as tmp:
        executable=str(Path(tmp)/'prime_grh')
        subprocess.run(['g++','-O3','-std=c++17',str(root/'prime_grh.cpp'),'-o',executable,'-lgmpxx','-lgmp'],check=True)
        def check(value):
            raw=subprocess.run([executable],input=value+'\n',text=True,capture_output=True,check=True)
            record=json.loads(raw.stdout)
            assert record['n']==value and record['composite_witness']==0
            assert record['primes_tested']==42602 and record['base_limit']==514089
            return record
        with ThreadPoolExecutor(max_workers=6) as executor:
            records=list(executor.map(check,values))
    (root/'data'/'new-primality.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    main()
