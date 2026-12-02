#!/usr/bin/env python3
"""Compile exact published sources and audit every public theorem."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, time
HERE = Path(__file__).resolve().parent
DATA = HERE.parents[2] / 'artifacts' / 'reverse-route-atlas'
MODULES = [('PrimeFoundation','BitRouteCore'),('RouteGeometry','ReverseRoutes'),
           ('RouteCount','ReverseRouteCount'),('Algebra','ReverseRoutes.Algebra'),
           ('Encoding','ReverseRoutes.Encoding'),('NextStep','ReverseRoutes.NextStep')]
ALLOWED = {'propext','Classical.choice','Quot.sound'}


def clean_source(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; out.append('  '); i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2
        elif depth:
            out.append('\n' if text[i]=='\n' else ' '); i += 1
        elif text.startswith('--', i):
            end=text.find('\n',i)
            if end<0: end=len(text)
            out.append(' '*(end-i)); i=end
        else:
            out.append(text[i]); i+=1
    assert depth==0
    return ''.join(out)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    args=parser.parse_args()
    version=subprocess.check_output([args.lean,'--version'],text=True).strip()
    assert 'version 4.35.0,' in version, version
    logs=DATA/'lean-logs'; logs.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ); env['LEAN_PATH']=str(HERE)
    rows, names=[],[]
    for module,namespace in MODULES+[('ReverseRouteAtlas','')]:
        source=(HERE/(module+'.lean')).read_text()
        clean=clean_source(source)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|bv_decide)\b',clean),module
        matches=re.findall(r'(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:(private)\s+)?theorem\s+([^\s(:\[]+)',clean)
        public=[namespace+'.'+n for private,n in matches if not private]
        names.extend(public)
        start=time.perf_counter()
        r=subprocess.run([args.lean,'-o',module+'.olean',module+'.lean'],cwd=HERE,
                         env=env,text=True,capture_output=True,timeout=240)
        (logs/(module+'.log')).write_text(r.stdout+r.stderr)
        row=dict(module=module,exit_code=r.returncode,elapsed_seconds=time.perf_counter()-start,
                 source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                 theorem_declarations=len(matches),public_theorems=public)
        rows.append(row)
        print(json.dumps({k:v for k,v in row.items() if k!='public_theorems'}),flush=True)
        if r.returncode: raise SystemExit(r.stdout+r.stderr)
    audit='import ReverseRouteAtlas\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n'
    (HERE/'Audit.lean').write_text(audit)
    r=subprocess.run([args.lean,'Audit.lean'],cwd=HERE,env=env,text=True,capture_output=True,timeout=240)
    output=r.stdout+r.stderr; (logs/'Audit.log').write_text(output)
    if r.returncode: raise SystemExit(output)
    used=set()
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',output):
        used.update(x.strip() for x in group.split(',') if x.strip())
    assert used<=ALLOWED, used-ALLOWED
    count=output.count('depends on axioms:')+output.count('does not depend on any axioms')
    assert count==len(names),(count,len(names))
    receipt=dict(compiler=version,modules=rows,all_compiled=True,
                 public_theorem_count=len(names),theorem_declaration_count=sum(x['theorem_declarations'] for x in rows),
                 public_axiom_audit_count=count,axiom_dependencies=sorted(used),
                 no_unproved_placeholders=True,public_byline='Dom the Developer',
                 limitations=['No efficient uniform factor selector is proved.',
                              'Exact all-width partner-degree growth remains conjectural.',
                              'Complete-interval vertex/edge counts and polynomial obstruction are written proofs.',
                              'Dataset and exhaustive fixed-order counts are Python measurements.'])
    (DATA/'lean-verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items() if k!='modules'},indent=2))


if __name__=='__main__': main()
