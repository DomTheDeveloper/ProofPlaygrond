#!/usr/bin/env python3
"""Finalize bounded replay evidence without launching any Lean compiler."""
from pathlib import Path
import ast
import hashlib
import json
import re
import subprocess
import zipfile

ROOT=Path(__file__).resolve().parent
REPO=Path('/tmp/math-lean-audit-2b78472bc0c2-20261202')
BASE='5a551c3e328ff432b8ea5e566426f34a97748a98'
LEANROOT=Path('/workspace/scratch/91b4d25a24a5/toolchains/lean-4.35.0-linux')
receipt=json.loads((ROOT/'receipt.json').read_text())
tree=subprocess.check_output(['git','ls-tree','-r',BASE,'--','problems/rsa/lean'],cwd=REPO,text=True)
blobs={line.split('\t',1)[1]:line.split('\t',1)[0].split()[2] for line in tree.splitlines()}
parsed=ast.parse((ROOT/'replay_pinned.py').read_text())
clean_def=next(n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name=='clean_source')
ns={}
exec(compile(ast.Module(body=[clean_def],type_ignores=[]),'clean_source','exec'),ns)
clean=ns['clean_source']
libs=[Path(x) for x in receipt['dependency_olean_paths']]
builtin=LEANROOT/'lib/lean'

for name,project in receipt['projects'].items():
    source=ROOT/'projects'/name/'source'
    inventory={}
    for file in sorted(source.rglob('*.lean')):
        rel=file.relative_to(source)
        module='.'.join(rel.with_suffix('').parts)
        path=project['source_prefix']+'/'+rel.as_posix()
        data=file.read_bytes()
        git_hash=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if blobs.get(path)!=git_hash: raise RuntimeError('Pinned git blob mismatch: '+path)
        text=clean(data.decode())
        imports=[]
        for line in text.splitlines():
            m=re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?(.*)$',line)
            if m: imports.extend(m.group(1).split())
        inventory[module]={
            'source_path':path,'module':module,
            'source_sha256':hashlib.sha256(data).hexdigest(),'source_git_blob':git_hash,
            'imports':imports,
            'source_forbidden_constructs':re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|bv_decide)\b|Lean\.(?:ofReduce|ofReduceBool|trustCompiler)',text),
            'eval_directives':len(re.findall(r'^\s*#eval\b',text,re.M)),
            'source_matches_pinned_git_blob':True,
        }
    cache={}
    def external_closure(module,seen=()):
        if module in cache:return cache[module]
        if module in seen:return {'LOCAL_IMPORT_CYCLE:'+module}
        out=set()
        for dep in inventory[module]['imports']:
            if dep in inventory:out|=external_closure(dep,seen+(module,))
            elif not (builtin/Path(*dep.split('.')).with_suffix('.olean')).is_file():out.add(dep)
        cache[module]=out
        return out
    for module,info in inventory.items():
        if module in project['files']:
            row=project['files'][module]
            if row['source_sha256']!=info['source_sha256']: raise RuntimeError('Recorded source mismatch.')
            row['source_matches_pinned_git_blob']=True
            if row['status']=='timeout':row.setdefault('timeout_seconds',180)
            continue
        ext=sorted(external_closure(module))
        missing=[dep for dep in ext if not any((p/Path(*dep.split('.')).with_suffix('.olean')).is_file() for p in libs)]
        row=dict(info)
        row.update(status='not_checked_after_environment_block',compiler_invoked=False,
                   dependency_kind='stdlib_only' if not ext else 'external_imports',
                   transitive_external_imports=ext,unavailable_external_modules=missing,
                   reason='Replay stopped after two 180-second Mathlib source timeouts and a 30-second import-only timeout. This file was not compiled; no theorem failure is inferred.')
        if row['source_forbidden_constructs']:
            row['status']='not_checked_forbidden_source'
            row['reason']='Pinned historical source contains a construct rejected by repository proof policy; this replay does not use the separate working-tree repair.'
        project['files'][module]=row

rows=[x for p in receipt['projects'].values() for x in p['files'].values()]
receipt.update(status='complete_with_environment_limits',
    counts={s:sum(r['status']==s for r in rows) for s in sorted({r['status'] for r in rows})},
    recorded_files=len(rows),
    compiler_attempted_files=sum(r['status'] in {'success','compile_error','process_signal','timeout'} for r in rows),
    warning_count=sum(r.get('warning_count',0) for r in rows),
    initial_priority_compiler_concurrency=2,resumed_compiler_concurrency=1,
    compiler_error_count=sum(r['status']=='compile_error' for r in rows),
    import_only_diagnostic='import-diagnostic.json',
    excluded_toolchain_profiles='scope.json',
    dependency_cache_revisions='cache-revisions.json',
    completed_source_integrity_check=f'All {len(rows)} extracted Lean source files matched their exact pinned Git blob identifiers.',
    verification_scope='Fresh compilation of attempted exact pinned source files. Existing selected #print axioms output is preserved; this is not an exhaustive axiom audit of every historical declaration.',
    no_theorem_failure_inferred_from_timeouts=True)
(ROOT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
summary={k:receipt[k] for k in ['base_commit','compiler','status','recorded_files',
    'compiler_attempted_files','counts','warning_count','compiler_error_count']}
summary['successful_files']=[r['source_path'] for r in rows if r['status']=='success']
summary['timed_out_files']=[{'path':r['source_path'],'elapsed_seconds':r['elapsed_seconds'],
                            'timeout_seconds':r['timeout_seconds'],'log':r['log']} for r in rows if r['status']=='timeout']
(ROOT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(ROOT/'README.txt').write_text('''Pinned Lean 4.35 replay evidence

Base: DomTheDeveloper/math at 5a551c3e328ff432b8ea5e566426f34a97748a98.
Every extracted source hash was matched to the exact Git blob at that commit.
No tracked source or shared dependency cache was modified.

Read summary.json first and receipt.json for complete per-file status.
Successful source compilations, explicit timeouts and unattempted files are
separate categories. No Lean elaboration error was observed in this bounded
run. An import-only Mathlib diagnostic timed out before producing output;
the remaining broad replay was stopped instead of repeating that condition.

scope.json lists other-version profiles excluded without silent ports.
cache-revisions.json and engine-cache.json identify existing matching caches.
Logs preserve exact compiler output, including selected existing axiom reports.
The nested-restoration Examples timeout concerns private definitions and #eval
demonstrations; it contains no theorem declaration. Its complete imported
BinaryMultiplication dependency/aggregate closure compiled successfully.

replay_pinned.py is the environment-specific reproduction harness. Its REPO,
LEAN and PACKAGES constants identify the exact local resources used. It reuses
unchanged successful outputs when resuming and honors a PAUSE file before
launching another compiler. Review those paths and remove PAUSE only when the
import/runtime limitation is resolved. No additional run is currently active.
finalize_receipt.py records all remaining sources as unattempted, checks their
Git blob identities, and builds this evidence archive without invoking Lean.
''')
deliver=['README.txt','receipt.json','summary.json','scope.json','cache-revisions.json',
         'engine-cache.json','import-diagnostic.json','import-diagnostic.log','ImportDiagnostic.lean',
         'receipt-mathlib-only.json','remaining-stdlib-candidates.json','replay_pinned.py',
         'finalize_receipt.py']
bundle=ROOT/'pinned-replay-evidence.zip'
with zipfile.ZipFile(bundle,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for rel in deliver:
        p=ROOT/rel
        if p.exists():z.write(p,rel)
    for p in sorted(ROOT.glob('projects/*/logs/*.log')):z.write(p,p.relative_to(ROOT))
print(json.dumps(summary,indent=2))
print(json.dumps({'bundle':str(bundle),'bytes':bundle.stat().st_size,
                  'sha256':hashlib.sha256(bundle.read_bytes()).hexdigest()},indent=2))
