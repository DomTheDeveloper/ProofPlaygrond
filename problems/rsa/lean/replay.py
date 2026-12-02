"""Recompile historical collections in a pinned, prepared environment and isolate overlapping module names."""
from pathlib import Path
import argparse,os,json,re,subprocess,tempfile,sys
R=Path(__file__).resolve().parent

def checked_compiler_version(command, expected, *, cwd=None):
    """Reject an override or prepared checkout using a different Lean release."""
    banner = subprocess.check_output(command, cwd=cwd, text=True).strip()
    match = re.match(r"Lean \(version ([^,\s)]+)", banner)
    if match is None or match.group(1) != expected.removeprefix("v"):
        raise RuntimeError(f"Expected Lean {expected}, but {command!r} reported {banner!r}")
    return banner

def project_sources(src):
    """Keep one import root; dependencies and nested Lake projects have their own roots."""
    files = []
    nested = []
    for directory, children, names in os.walk(src):
        here = Path(directory)
        children[:] = sorted(name for name in children if name not in {".git", ".lake"})
        if here != src and ({"lakefile.toml", "lakefile.lean"} & set(names)):
            toolchain = here / "lean-toolchain"
            nested.append({
                "path": str(here.relative_to(src)),
                "toolchain": toolchain.read_text().strip() if toolchain.is_file() else None,
            })
            children.clear()
            continue
        files.extend(here / name for name in sorted(names)
                     if name.endswith(".lean") and name != "lakefile.lean")
    return files, nested

def replay(group):
    label=group["name"];v=group["version"];suffix=v.split(".")[1]
    src=R/'projects'/label
    if group.get("replay_script"):
        variable=group["replay_environment"]
        checkout=os.environ.get(variable)
        if not checkout:
            raise RuntimeError(f"{label} needs its pinned, patched project environment; set {variable} to the prepared checkout and read {src / group['replay_script']}")
        compiler_version=checked_compiler_version(["lake","env","lean","--version"],v,cwd=checkout)
        subprocess.run(["bash",str(src/group["replay_script"]),checkout],check=True)
        files,nested=project_sources(src)
        return {"project":label,"lean":v,"compiled_files":len(files),
                "excluded_nested_projects":nested,"replay_script":group["replay_script"],
                "compiler_version":compiler_version}
    compiler=os.environ.get("RSA_LEAN_"+suffix)
    libs=os.environ.get("RSA_LEAN_PATH_"+suffix)
    envdir=R/"environments"/v
    if not compiler:compiler=subprocess.check_output(["elan","which","lean"],cwd=envdir,text=True).strip()
    compiler_version=checked_compiler_version([compiler,"--version"],v)
    if libs is None:
        raw=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=envdir,text=True).strip()
        libs=os.pathsep.join(str((envdir/x).resolve()) for x in raw.split(os.pathsep) if x)
    src=R/'projects'/label
    files,nested=project_sources(src)
    paths={'.'.join(f.relative_to(src).with_suffix('').parts):f for f in files}
    for project in nested:
        print(f"{label}: separate nested project {project['path']} excluded; replay it with its own Lake configuration",file=sys.stderr)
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
    return {"project":label,"lean":v,"compiled_files":len(count),"excluded_nested_projects":nested,
            "compiler_version":compiler_version}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("projects",nargs="*");p.add_argument("--receipt",type=Path);args=p.parse_args()
    projects=json.loads((R/'projects.json').read_text());names={g['name'] for g in projects}
    if set(args.projects)-names:p.error("unknown collection")
    out=[replay(g) for g in projects if not args.projects or g["name"] in args.projects]
    if args.receipt:args.receipt.write_text(json.dumps(out,indent=2)+'\n')
    else:print(json.dumps(out,indent=2))
