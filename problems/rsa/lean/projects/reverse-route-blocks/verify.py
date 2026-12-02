#!/usr/bin/env python3
"""Clean-build the exact published block sources and audit all public theorems."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
RSA = HERE.parents[2]
ATLAS = HERE.parent/'reverse-route-atlas'
FOLLOWUP = HERE.parent/'reverse-route-followup'
SCALING = HERE.parent/'reverse-route-scaling'
DATA = RSA/'artifacts/reverse-route-blocks'
BUILD = HERE/'.lake/verification'
DEPENDENCIES = [(ATLAS,'PrimeFoundation','BitRouteCore'),
    (ATLAS,'Algebra','ReverseRoutes.Algebra'),
    (FOLLOWUP,'TreeStructure','ReverseRoutes.Structure'),
    (SCALING,'BlockLifting','ReverseRoutes.BlockLifting'),
    (SCALING,'BlockFormula','ReverseRoutes.BlockLifting')]
MODULES = [('AffineCount','ReverseRoutes.CompressedCount'),
    ('AffineMoments','ReverseRoutes.CompressedCount'),
    ('ProductWindows','ReverseRoutes.CompressedCount'),
    ('BlockRectangles','ReverseRoutes.CompressedCount'),
    ('ScanGeometry','ReverseRoutes.ScanGeometry')]
ALLOWED = {'propext','Classical.choice','Quot.sound'}
FORBIDDEN = re.compile(r'\b(sorry|admit|axiom|native_decide|bv_decide)\b')
DECLARATIONS = re.compile(r'(?m)^\s*(?:@\[[^\n]*\]\s*)?(?:(private)\s+)?theorem\s+([^\s(:\[]+)')
FROZEN_SHA256 = {'PrimeFoundation': 'e302214353a619b2842d54af1e944f1e85f7acc9d6f1d1435b17747c7d3d45bc', 'Algebra': 'ed42bddada050c9380df73aacab2567df93f1f0e8afdcfe37fa8c93ef2a628ed', 'TreeStructure': 'b4942979296df6ac2496dd49ce1f19cc2fdc68e8fc26655d6e32669eb63297a9', 'BlockLifting': 'b5d056331300aa01877051eb0eb326aa4bda5d6ca05a0f8d9296bb3347fd1a99', 'BlockFormula': '70c88e5b67032f7d43ab4cae62a4d94188d3fd58c73c5b627bd9758f0547f291', 'AffineCount': '056ce4ea3bc9854e5d6f40b870485196856bc7d74fc4ed8d2bfebf424c382d69', 'AffineMoments': '1f555499f053559b72f63045cb9e8bfd3d1f9f89d14bad3c00eb89298059ccc8', 'ProductWindows': 'dd021305f9e73e6878cf31897209e895dacf5c36bc6eac1dbe95ddc35004c56c', 'BlockRectangles': 'c861550beed36bde3193bfdab57384097c400a77f0bc6f7ee10a7afb3817a7df', 'ScanGeometry': '2b99f2ca2c8a900abb2f753ed1ef2f62febdb42eeb4d66795ccf70c2f7e4550f', 'ReverseRouteBlocks': '063aa1d8fdaef0615c8561fc26a889541e6e677deaf48021dbdcffa57e7d2e24'}
_spec = importlib.util.spec_from_file_location('atlas_verifier',ATLAS/'verify.py')
_atlas_verifier = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_atlas_verifier)
clean_source = _atlas_verifier.clean_source


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_info(directory,module,namespace):
    path=directory/(module+'.lean');clean=clean_source(path.read_text())
    bad=FORBIDDEN.search(clean)
    if bad:raise RuntimeError(f'Forbidden proof construct in {path}: {bad.group()}')
    digest=sha256(path)
    if digest!=FROZEN_SHA256[module]:raise RuntimeError(f'Frozen source changed: {module}')
    declarations=DECLARATIONS.findall(clean)
    public=[(namespace+'.'if namespace else '')+name for private,name in declarations if not private]
    return path,{'module':module,'source_path':str(path.relative_to(RSA)),
      'source_sha256':digest,'theorem_declarations':len(declarations),'public_theorems':public}


def run(command,*,cwd,env,log,timeout):
    start=time.perf_counter()
    result=subprocess.run(command,cwd=cwd,env=env,text=True,capture_output=True,timeout=timeout)
    output=result.stdout+result.stderr;log.write_text(output)
    if result.returncode or 'warning:' in output:
        raise RuntimeError(f'Failed or warning-bearing command {command}:\n{output}')
    return output,time.perf_counter()-start


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--lake',default=None)
    parser.add_argument('--timeout',type=int,default=600)
    args=parser.parse_args()
    lean=str(Path(shutil.which(args.lean) or args.lean).resolve())
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.35.0,' not in version:raise RuntimeError(f'Expected Lean 4.35.0: {version}')
    lake=args.lake or str(Path(lean).with_name('lake'))
    logs=DATA/'lean-logs';logs.mkdir(parents=True,exist_ok=True)
    if BUILD.exists():shutil.rmtree(BUILD)
    BUILD.mkdir(parents=True)
    env=dict(os.environ,LEAN_PATH=str(BUILD))
    env['PATH']=str(Path(lean).parent)+os.pathsep+env.get('PATH','')
    reused=[];rows=[];names=[]
    inventory=DEPENDENCIES+[(HERE,m,ns)for m,ns in MODULES]+[(HERE,'ReverseRouteBlocks','')]
    for directory,module,namespace in inventory:
        path,row=source_info(directory,module,namespace)
        output,elapsed=run([lean,'-o',str(BUILD/(module+'.olean')),str(path)],
          cwd=directory,env=env,log=logs/(module+'.log'),timeout=args.timeout)
        row.update(exit_code=0,warning_count=0,elapsed_seconds=elapsed)
        if directory==HERE:rows.append(row);names.extend(row['public_theorems'])
        else:reused.append(row)
        print(json.dumps({k:v for k,v in row.items()if k!='public_theorems'}),flush=True)
    if len(names)!=43 or len(set(names))!=43:
        raise RuntimeError(f'Expected 43 distinct public theorems, got {len(names)}')
    audit='import ReverseRouteBlocks\n\n'+''.join('#print axioms '+n+'\n'for n in names)
    (HERE/'Audit.lean').write_text(audit)
    output,audit_time=run([lean,str(HERE/'Audit.lean')],cwd=HERE,env=env,
      log=logs/'Audit.log',timeout=args.timeout)
    audited=re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",output)
    if audited!=names:raise RuntimeError('Axiom audit does not cover the exact public inventory')
    used=set()
    for group in re.findall(r'depends on axioms:\s*\[([^]]*)\]',output):
        used.update(x.strip()for x in group.split(',')if x.strip())
    if not used<=ALLOWED:raise RuntimeError(f'Unexpected axioms: {used-ALLOWED}')
    lake_env=dict(env);lake_env.pop('LEAN_PATH',None)
    lake_output,lake_time=run([lake,'build'],cwd=HERE,env=lake_env,
      log=logs/'lake-build.log',timeout=max(900,args.timeout))
    for directory,module,namespace in inventory:source_info(directory,module,namespace)
    prior_receipt=RSA/'artifacts/reverse-route-scaling/lean-verification.json'
    receipt={'compiler':version,'public_byline':'Dom the Developer',
      'reused_dependency_modules':reused,'modules':rows,
      'all_compiled':True,'clean_source_build':True,
      'public_theorem_count':len(names),'theorem_declaration_count':sum(r['theorem_declarations']for r in rows),
      'public_axiom_audit_count':len(audited),'axiom_dependencies':sorted(used),
      'axiom_audit_elapsed_seconds':audit_time,'source_warning_count':0,
      'no_unproved_placeholders':True,
      'forbidden_constructs':['sorry','admit','axiom','native_decide','bv_decide'],
      'lake_build':{'exit_code':0,'elapsed_seconds':lake_time,'warning_count':0,'log':'lean-logs/lake-build.log'},
      'audit_source_sha256':sha256(HERE/'Audit.lean'),'verifier_sha256':sha256(Path(__file__)),
      'reused_scanner_source_sha256':sha256(ATLAS/'verify.py'),
      'lakefile_sha256':sha256(HERE/'lakefile.toml'),'toolchain_sha256':sha256(HERE/'lean-toolchain'),
      'lake_manifest_sha256':sha256(HERE/'lake-manifest.json'),
      'prior_integrated_receipt_sha256':sha256(prior_receipt),
      'component_public_theorem_counts':{'count':12,'moments':5,'product_windows':7,'multiplication_bridge':8,'scan_geometry':11},
      'main_count_theorem':'ReverseRoutes.CompressedCount.doublingRectangleCount_floor_formula',
      'main_moment_theorem':'ReverseRoutes.CompressedCount.rectangleMoment_eq_floor_sums',
      'conditional_exact_product':'ReverseRoutes.CompressedCount.singleton_doubling_box_exact',
      'exact_scan_update':'ReverseRoutes.ScanGeometry.envelopeNext_nonterminal',
      'limitations':[
        'Floor sums and moments are mathematical finite-list specifications; the separate Euclidean implementation and machine-cost bounds are not formalized here.',
        'The low multiplication prefix and candidate rectangle are supplied arguments; no efficient uniform construction of an isolating rectangle from N alone is proved.',
        'Canonical high-block word interpretation requires the stated nonnegative bounded coordinate ranges.',
        'The full-grid window restriction and exact envelope scan describe the specified certificates and updates, not arbitrary implicit graphs or factoring algorithms.',
        'The written prime-family scan bound and numerical 4096-bit arithmetic checks have separate evidence; they are not additional formalized theorems.',
        'No polynomial-time general factor selector or 4096-bit current-word-only routing construction is asserted.']}
    (DATA/'lean-verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({k:v for k,v in receipt.items()if k not in {'modules','reused_dependency_modules'}},indent=2))


if __name__=='__main__':main()
