#!/usr/bin/env python3
"""Read-only replay of pinned RSA Lean 4.35 sources in isolated project roots."""
from pathlib import Path
import concurrent.futures
import hashlib
import json
import os
import re
import subprocess
import threading
import time

HERE = Path(__file__).resolve().parent
REPO = Path('/tmp/math-lean-audit-2b78472bc0c2-20261202')
BASE = '5a551c3e328ff432b8ea5e566426f34a97748a98'
LEAN = Path('/workspace/scratch/91b4d25a24a5/toolchains/lean-4.35.0-linux/bin/lean')
PACKAGES = Path('/workspace/scratch/91b4d25a24a5/external-factoring-proof-review/.lake/packages')
LIBS = [p / '.lake/build/lib/lean' for p in
        [PACKAGES / x for x in ['mathlib','batteries','Qq','aesop','proofwidgets',
                                'plausible','LeanSearchClient','importGraph']]]
ENGINE = PACKAGES.parent.parent
ENGINE_PIN = 'c91cc3f4947caca8977e81a5d14244f73b5ae2b1'
if subprocess.check_output(['git','rev-parse','HEAD'],cwd=ENGINE,text=True).strip()!=ENGINE_PIN:
    raise RuntimeError('Existing engine source revision does not match replay profile.')
if subprocess.check_output(['git','diff','--name-only','HEAD','--','*.lean','lean-toolchain',
                            'lakefile.toml','lake-manifest.json'],cwd=ENGINE,text=True).strip():
    raise RuntimeError('Existing engine tracked sources have changed.')
LIBS.insert(0,ENGINE/'.lake/build/lib/lean')
BUILTIN = LEAN.parent.parent / 'lib/lean'
PREFIX = 'problems/rsa/lean/'
TIMEOUT = 180
LOCK = threading.Lock()

def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)

def blob(path):
    return git('show', BASE + ':' + path)

def clean_source(text):
    out = []
    i = depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif string:
            if text[i] == '\\' and i + 1 < len(text): out.extend('  '); i += 2
            elif text[i] == '"': string = False; out.append(' '); i += 1
            else: out.append('\n' if text[i] == '\n' else ' '); i += 1
        elif text.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end == -1: end = len(text)
            out.extend(' ' * (end-i)); i=end
        elif text[i] == '"': string = True; out.append(' '); i += 1
        else: out.append(text[i]); i += 1
    return ''.join(out)

PATHS = git('ls-tree','-r','--name-only',BASE,'--',PREFIX).decode().splitlines()
MANIFEST = json.loads(blob(PREFIX+'projects.json'))
VERSION = subprocess.check_output([str(LEAN),'--version'],text=True).strip()
STATE = {
    'base_commit':BASE,
    'repository':'DomTheDeveloper/math',
    'compiler':VERSION,
    'compiler_path':str(LEAN),
    'mathlib_revision':'56a005855ea17e0b0958f73ec801ae140b0a1679',
    'dependency_olean_paths':[str(p) for p in LIBS],
    'source_policy':'Exact git blobs from base commit, never current working-tree sources.',
    'timeout_seconds_per_file':TIMEOUT,
    'compiler_concurrency':1,
    'projects':{},
    'status':'running',
}
PREVIOUS = json.loads((HERE/'receipt.json').read_text()) if (HERE/'receipt.json').exists() else {}
STATE['resumed_from_existing_receipt']=bool(PREVIOUS)
STATE['engine_source_revision']=ENGINE_PIN
STATE['engine_cache_receipt']='engine-cache.json'

def save():
    tmp=HERE/'receipt.json.tmp'
    tmp.write_text(json.dumps(STATE,indent=2)+'\n')
    tmp.replace(HERE/'receipt.json')

def known_external(module):
    rel=Path(*module.split('.')).with_suffix('.olean')
    return any((root/rel).is_file() for root in [BUILTIN,*LIBS])

class Project:
    def __init__(self, name, prefix, version):
        self.name=name
        self.prefix=prefix
        self.version=version
        self.root=HERE/'projects'/name
        self.src=self.root/'source'
        self.out=self.root/'objects'
        self.logs=self.root/'logs'
        for p in [self.src,self.out,self.logs]: p.mkdir(parents=True,exist_ok=True)
        self.modules={}
        self.active=set()
        self.rows={}
        for path in PATHS:
            if not path.startswith(prefix+'/') or not path.endswith('.lean'): continue
            rel=Path(path[len(prefix)+1:])
            module='.'.join(rel.with_suffix('').parts)
            data=blob(path)
            file=self.src/rel
            file.parent.mkdir(parents=True,exist_ok=True)
            file.write_bytes(data)
            clean=clean_source(data.decode())
            imports=[]
            for line in clean.splitlines():
                m=re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(?:all\s+)?(.*)$',line)
                if m: imports.extend(m.group(1).split())
            forbidden=re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|bv_decide)\b|Lean\.(?:ofReduce|ofReduceBool|trustCompiler)',clean)
            self.modules[module]=(file,rel,{
                'source_path':path,'module':module,'source_sha256':hashlib.sha256(data).hexdigest(),
                'source_git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
                'imports':imports,'source_forbidden_constructs':forbidden,
                'eval_directives':len(re.findall(r'^\s*#eval\b',clean,re.M)),
            })
        old=PREVIOUS.get('projects',{}).get(name,{}).get('files',{})
        for mod,row in old.items():
            if mod not in self.modules: continue
            _,rel,current=self.modules[mod]
            if row['source_sha256']!=current['source_sha256']:
                raise RuntimeError('Cannot resume a changed pinned source: '+current['source_path'])
            if row['status'] in {'success','compile_error','process_signal','timeout','skipped_forbidden_construct'}:
                if row['status']=='success' and not (self.out/rel).with_suffix('.olean').exists():
                    raise RuntimeError('Successful prior output is missing: '+mod)
                row=dict(row)
                row.setdefault('dependency_olean_paths',PREVIOUS.get('dependency_olean_paths',[]))
                self.rows[mod]=row
        STATE['projects'][name]={
            'source_prefix':prefix,'lean_profile':version,
            'module_count':len(self.modules),'files':self.rows,
        }
        manifests=[p for p in PATHS if p in {prefix+'/lake-manifest.json',prefix+'/lean-toolchain'}]
        for p in manifests:
            d=blob(p)
            (self.root/Path(p).name).write_bytes(d)
        if (self.root/'lake-manifest.json').exists():
            pkgs=json.loads((self.root/'lake-manifest.json').read_text()).get('packages',[])
            STATE['projects'][name]['declared_mathlib_pins']=[p.get('rev') for p in pkgs if p.get('name')=='mathlib']

    def record(self,module,row):
        with LOCK:
            self.rows[module]=row
            save()
            print(json.dumps({'project':self.name,'module':module,'status':row['status'],
                              'seconds':row.get('elapsed_seconds'),'warnings':row.get('warning_count')}),flush=True)

    def build(self,module):
        if module in self.rows: return self.rows[module]['status']=='success'
        file,rel,base=self.modules[module]
        row=dict(base)
        if self.version!='v4.35.0':
            row.update(status='skipped_toolchain',reason='Exact pinned Lean toolchain is not 4.35.0.')
            self.record(module,row); return False
        pins=STATE['projects'][self.name].get('declared_mathlib_pins',[])
        if pins and any(p!='56a005855ea17e0b0958f73ec801ae140b0a1679' for p in pins):
            row.update(status='skipped_dependency_pin',reason='Mathlib revision differs from prepared exact cache.')
            self.record(module,row); return False
        if row['source_forbidden_constructs']:
            row.update(status='skipped_forbidden_construct',reason='Pinned source uses a proof construct rejected by repository policy.')
            self.record(module,row); return False
        if module in self.active: raise RuntimeError('Cyclic local imports: '+self.name+':'+module)
        self.active.add(module)
        missing=[dep for dep in row['imports'] if dep not in self.modules and not known_external(dep)]
        failed=[]
        for dep in row['imports']:
            if dep in self.modules and not self.build(dep): failed.append(dep)
        self.active.remove(module)
        if missing or failed:
            row.update(status='skipped_dependencies',missing_external_modules=missing,failed_local_modules=failed)
            self.record(module,row); return False
        target=(self.out/rel).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        # External coordination can pause new compiler launches without touching
        # either active proofs or any completed result.
        announced=False
        while (HERE/'PAUSE').exists():
            if not announced:
                print(json.dumps({'project':self.name,'module':module,'status':'waiting_at_file_boundary'}),flush=True)
                announced=True
            time.sleep(1)
        command=[str(LEAN),'-j1','--root='+str(self.src),'-o',str(target),str(file)]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[self.out,*LIBS])),LEAN_NUM_THREADS='1')
        start=time.monotonic()
        log=self.logs/(module+'.log')
        try:
            r=subprocess.run(command,cwd=self.src,env=env,text=True,capture_output=True,timeout=TIMEOUT)
            output=r.stdout+r.stderr
            status='success' if r.returncode==0 else ('process_signal' if r.returncode<0 else 'compile_error')
            row.update(status=status,exit_code=r.returncode)
            if r.returncode<0: row['signal']=-r.returncode
        except subprocess.TimeoutExpired as e:
            def txt(x): return x.decode(errors='replace') if isinstance(x,bytes) else (x or '')
            output=txt(e.stdout)+txt(e.stderr)
            row.update(status='timeout',exit_code=None)
        row.update(elapsed_seconds=round(time.monotonic()-start,3),warning_count=output.count('warning:'),
                   log=str(log.relative_to(HERE)),command=command,
                   dependency_olean_paths=[str(p) for p in LIBS])
        log.write_text(output)
        row['source_unchanged']=hashlib.sha256(file.read_bytes()).hexdigest()==row['source_sha256']
        if not row['source_unchanged']: raise RuntimeError('Extracted source changed: '+str(file))
        self.record(module,row)
        return row['status']=='success'

    def all(self):
        for mod in sorted(self.modules): self.build(mod)

def main():
    groups={g['name']:g for g in MANIFEST}
    projects={}
    for name in ['interval-residues','nested-restoration']:
        projects[name]=Project(name,PREFIX+'projects/'+name,groups[name]['version'])
    save()
    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        todo=[pool.submit(projects['interval-residues'].build,'Budget.Search'),
              pool.submit(projects['nested-restoration'].build,'Examples')]
        for f in todo: f.result()
    with LOCK:
        STATE['priority_targets_complete']=True
        save()
    candidates=[g for g in MANIFEST if g['version']=='v4.35.0']
    for g in candidates:
        if g['name'] not in projects:
            projects[g['name']]=Project(g['name'],PREFIX+'projects/'+g['name'],g['version'])
    extras={
        'factor-error':PREFIX+'projects/factor-error',
        'sawtooth-regulator':PREFIX+'projects/sawtooth-regulator',
        'signed-midpoints':PREFIX+'projects/signed-midpoints',
        'gcd-sunflowers-supplement':PREFIX+'projects/gcd-sunflowers/supplement',
        'pascal-prediction':PREFIX+'pascal-prediction',
    }
    for name,prefix in extras.items(): projects[name]=Project(name,prefix,'v4.35.0')
    with concurrent.futures.ThreadPoolExecutor(max_workers=1) as pool:
        for f in concurrent.futures.as_completed([pool.submit(p.all) for p in projects.values()]): f.result()
    with LOCK:
        STATE['status']='complete'
        rows=[r for p in STATE['projects'].values() for r in p['files'].values()]
        STATE['counts']={s:sum(r['status']==s for r in rows) for s in sorted({r['status'] for r in rows})}
        STATE['recorded_files']=len(rows)
        STATE['warning_count']=sum(r.get('warning_count',0) for r in rows)
        save()
        print(json.dumps({'final':STATE['counts'],'files':len(rows),'receipt':str(HERE/'receipt.json')}),flush=True)

if __name__=='__main__': main()
