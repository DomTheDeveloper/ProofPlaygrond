"""Recompile historical collections in a pinned, prepared environment and isolate overlapping module names."""
from pathlib import Path
import argparse,os,json,re,subprocess,tempfile
R=Path(__file__).resolve().parent

def replay(group):
    label=group["name"];v=group["version"];suffix=v.split(".")[1]
    compiler=os.environ.get("RSA_LEAN_"+suffix)
    libs=os.environ.get("RSA_LEAN_PATH_"+suffix)
    envdir=R/"environments"/v
    if not compiler:compiler=subprocess.check_output(["elan","which","lean"],cwd=envdir,text=True).strip()
    if libs is None:
        raw=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=envdir,text=True).strip()
        libs=os.pathsep.join(str((envdir/x).resolve()) for x in raw.split(os.pathsep) if x)
    src=R/'projects'/label
    paths={'.'.join(f.relative_to(src).with_suffix('').parts):f for f in src.rglob('*.lean')}
    count=set();active=set()
    with tempfile.TemporaryDirectory(prefix='rsa-lean-') as td:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([td,libs]),LEAN_NUM_THREADS="1")
        def build(mod):
            if mod in count:return
            if mod in active:raise ValueError("cyclic import "+mod)
            active.add(mod);f=paths[mod]
            for dep in re.findall(r"(?m)^\s*(?:public |private )?import (?:all )?([\w.]+)",f.read_text()):
                if dep in paths:build(dep)
            output=(Path(td)/f.relative_to(src)).with_suffix('.olean');output.parent.mkdir(parents=True,exist_ok=True)
            subprocess.run([compiler,"-j1","--root="+str(src),"-o",str(output),str(f)],cwd=src,env=env,check=True)
            active.remove(mod);count.add(mod)
        for mod in sorted(paths):build(mod)
    return {"project":label,"lean":v,"compiled_files":len(count)}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("projects",nargs="*");p.add_argument("--receipt",type=Path);args=p.parse_args()
    projects=json.loads((R/'projects.json').read_text());names={g['name'] for g in projects}
    if set(args.projects)-names:p.error("unknown collection")
    out=[replay(g) for g in projects if not args.projects or g["name"] in args.projects]
    if args.receipt:args.receipt.write_text(json.dumps(out,indent=2)+'\n')
    else:print(json.dumps(out,indent=2))
