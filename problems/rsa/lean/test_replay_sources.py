"""Regression for mixing Lake roots/toolchains and dependency copies in archive replay."""
import importlib.util
from pathlib import Path
import tempfile,json
import os
from unittest.mock import patch
spec=importlib.util.spec_from_file_location('replay_fixed',str(Path(__file__).with_name('replay.py')))
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
with tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp)
 files={'lakefile.toml':'name="parent"','Main.lean':'import Sub.Helper','Sub/Helper.lean':'def answer := 42',
        'nested/lakefile.toml':'name="child"','nested/lean-toolchain':'leanprover/lean4:v4.35.0',
        'nested/Local.lean':'import Main','nested/deeper/Proof.lean':'theorem id (p : Prop) (h : p) : p := h',
        '.lake/packages/foreign/Proof.lean':'import Mathlib',
        'lean_child/lakefile.lean':'import Lake','lean_child/Local.lean':'def value := 7'}
 for path,text in files.items():
  p=root/path;p.parent.mkdir(exist_ok=True,parents=True);p.write_text(text)
 selected,nested=module.project_sources(root)
 assert {str(p.relative_to(root)) for p in selected}=={'Main.lean','Sub/Helper.lean'}
 assert {x['path'] for x in nested}=={'nested','lean_child'}
 assert next(x['toolchain'] for x in nested if x['path']=='nested')=='leanprover/lean4:v4.35.0'
real=Path(__file__).resolve().parent / 'projects' / 'gcd-sunflowers'
selected,nested=module.project_sources(real)
assert len(selected)==20,(len(selected),selected)
assert nested==[{'path':'supplement','toolchain':'leanprover/lean4:v4.35.0'}],nested
assert not any('supplement' in p.relative_to(real).parts for p in selected)
manifest=json.loads((Path(__file__).with_name('projects.json')).read_text())
grid=next(project for project in manifest if project['name']=='grid-cost')
assert grid['version']=='v4.35.0'
assert grid['historical_version']=='v4.33.1'
good_version='Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit test, Release)'
wrong_version='Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit test, Release)'
with patch.dict(os.environ, {}, clear=True):
 try:
  module.replay(grid)
 except RuntimeError as error:
  assert 'RSA_GRID_COST_REPO' in str(error)
 else:
  raise AssertionError('A patched project must not silently use an unpatched environment')
with patch.dict(os.environ, {'RSA_GRID_COST_REPO':'/prepared/patched-checkout'}, clear=True):
 with patch.object(module.subprocess, 'check_output', return_value=good_version+'\n') as probe, \
      patch.object(module.subprocess, 'run') as invoke:
  receipt=module.replay(grid)
  probe.assert_called_once_with(['lake','env','lean','--version'],cwd='/prepared/patched-checkout',text=True)
  assert invoke.call_args.args[0]==['bash',str(module.R/'projects/grid-cost/replay-study.sh'),'/prepared/patched-checkout']
  assert invoke.call_args.kwargs=={'check':True}
  assert receipt['lean']=='v4.35.0' and receipt['compiled_files']==7
  assert receipt['compiler_version']==good_version
with tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp)
 source=root/'projects'/'compiler-version'
 source.mkdir(parents=True)
 (source/'Probe.lean').write_text('theorem probe (p : Prop) (h : p) : p := h\n')
 group={'name':'compiler-version','version':'v4.35.0'}
 overrides={'RSA_LEAN_35':'/prepared/lean','RSA_LEAN_PATH_35':'/prepared/lib'}
 with patch.object(module,'R',root),patch.dict(os.environ,overrides,clear=True):
  for banner in (wrong_version,'not a Lean version banner'):
   with patch.object(module.subprocess,'check_output',return_value=banner+'\n') as probe, \
        patch.object(module.subprocess,'run') as invoke:
    try:
     module.replay(group)
    except RuntimeError as error:
     assert 'Expected Lean v4.35.0' in str(error) and banner in str(error)
    else:
     raise AssertionError('A mismatched or unrecognized compiler must not be recorded as the pinned release')
    probe.assert_called_once_with(['/prepared/lean','--version'],cwd=None,text=True)
    invoke.assert_not_called()
  with patch.object(module.subprocess,'check_output',return_value=good_version+'\n') as probe, \
       patch.object(module.subprocess,'run') as invoke:
   receipt=module.replay(group)
   probe.assert_called_once_with(['/prepared/lean','--version'],cwd=None,text=True)
   assert invoke.call_count==1
   assert receipt['lean']=='v4.35.0' and receipt['compiled_files']==1
   assert receipt['compiler_version']==good_version
print(json.dumps({'synthetic_root_isolation':'passed','actual_archive':'gcd-sunflowers','original_recursive_count':len(list(real.rglob('*.lean'))),'correct_parent_count':len(selected),'excluded_nested_projects':nested,'compiler_version_mismatch_rejected_before_compile':'passed','unrecognized_compiler_banner_rejected':'passed','actual_compiler_version_recorded':'passed'},indent=2))
