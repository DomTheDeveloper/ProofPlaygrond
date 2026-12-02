"""Exercise resume decisions with a tiny compiler stub, without a Lean rebuild.

By Dom the Developer. The stub deliberately emits import-only objects whose
bytes do not change when imported sources change. These tests validate the
driver's cache decisions, not any mathematical proof or Lean kernel behavior.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest


CHECKER = Path(__file__).resolve().parents[1] / 'check_master.py'
STUB = '''from pathlib import Path
import json, sys
base = Path(__file__).parent
if '--version' in sys.argv:
    print((base / 'compiler-version.txt').read_text().strip())
    raise SystemExit(0)
source = Path(sys.argv[-1])
dest = Path(sys.argv[sys.argv.index('-o') + 1])
with (base / 'compiler-calls.jsonl').open('a') as calls:
    calls.write(json.dumps(str(source)) + '\\n')
body = '\\n'.join(line for line in source.read_text().splitlines()
                 if not line.startswith('--'))
dest.write_text('compiler-stub object ' + str(source) + '\\n' + body)
'''


class ResumeRegression(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='master-resume-test-')
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root, self.out = self.base / 'sources', self.base / 'objects'
        self.root.mkdir()
        self.compiler = self.base / 'lean-stub'
        self.compiler.write_text('#!' + sys.executable + '\n' + STUB)
        self.compiler.chmod(0o755)
        self.version = self.base / 'compiler-version.txt'
        self.version.write_text('Lean (version 4.35.0, test revision A)\n')
        (self.root / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        (self.root / 'lake-manifest.json').write_text('{"packages": []}\n')
        for name, source in {'Leaf': 'def leaf : Nat := 1\n',
                             'Bridge': 'import Leaf\n',
                             'Master': 'import Bridge\n'}.items():
            (self.root / (name + '.lean')).write_text(source)

    def run_checker(self, *, resume=False, expected=0):
        command = [sys.executable, str(CHECKER), '--lean', str(self.compiler),
                   '--root', str(self.root), '--output', str(self.out),
                   '--skip-axiom-audit']
        if resume:
            command.append('--resume')
        env = os.environ.copy()
        env.pop('LEAN_PATH', None)
        result = subprocess.run(command, capture_output=True, text=True, env=env,
                                timeout=20)
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result

    def receipt(self):
        return json.loads((self.out / 'verification.json').read_text())

    def records(self):
        return {m['module']: m for m in self.receipt()['modules']}

    def assert_fresh(self, *modules):
        fresh = set(modules)
        for name, record in self.records().items():
            expected = 'fresh_compilation' if name in fresh else 'reused_matching_compilation'
            self.assertEqual(record['verification'], expected, name)

    def calls(self):
        return (self.base / 'compiler-calls.jsonl').read_text().splitlines()

    def test_unchanged_resume_reuses_all_objects(self):
        self.run_checker()
        calls = self.calls()
        self.run_checker(resume=True)
        self.assert_fresh()
        self.assertEqual(self.calls(), calls)
        self.assertFalse(self.receipt()['success'])
        self.assertEqual(self.receipt()['axiom_audit'], 'not_run')

    def test_transitive_change_crosses_unchanged_import_only_object(self):
        self.run_checker()
        before = self.records()
        (self.root / 'Leaf.lean').write_text('def leaf : Nat := 2\n')
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')
        after = self.records()
        self.assertEqual(before['Bridge']['object_sha256'], after['Bridge']['object_sha256'])
        self.assertEqual(before['Master']['local_dependency_objects'],
                         after['Master']['local_dependency_objects'])
        self.assertNotEqual(before['Bridge']['closure_sha256'], after['Bridge']['closure_sha256'])

    def test_source_change_propagates_even_when_all_object_bytes_match(self):
        self.run_checker()
        before = self.records()
        leaf = self.root / 'Leaf.lean'
        leaf.write_text('-- changed source, identical stub object\n' + leaf.read_text())
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')
        for name, after in self.records().items():
            self.assertEqual(before[name]['object_sha256'], after['object_sha256'])

    def test_corrupted_object_is_recompiled_before_importer_reuse(self):
        self.run_checker()
        before = self.records()
        (self.out / 'Bridge.olean').write_bytes(b'corrupted object')
        self.run_checker(resume=True)
        self.assert_fresh('Bridge')
        self.assertEqual(before['Bridge']['object_sha256'],
                         self.records()['Bridge']['object_sha256'])

    def test_missing_object_is_recompiled(self):
        self.run_checker()
        (self.out / 'Leaf.olean').unlink()
        self.run_checker(resume=True)
        self.assert_fresh('Leaf')

    def test_missing_local_import_rejected_despite_cached_object(self):
        self.run_checker()
        calls = self.calls()
        (self.root / 'Leaf.lean').unlink()
        result = self.run_checker(resume=True, expected=1)
        self.assertIn('Missing local import: Leaf', result.stderr)
        self.assertEqual(self.calls(), calls)

    def test_legacy_receipt_without_schema_is_not_reused(self):
        self.run_checker()
        receipt = self.receipt()
        receipt.pop('resume_cache_schema')
        (self.out / 'verification.json').write_text(json.dumps(receipt))
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')

    def test_record_without_lineage_is_not_reused(self):
        self.run_checker()
        receipt = self.receipt()
        receipt['modules'][-1].pop('closure_sha256')
        receipt['modules'][-1].pop('local_dependency_fingerprints')
        (self.out / 'verification.json').write_text(json.dumps(receipt))
        self.run_checker(resume=True)
        self.assert_fresh('Master')

    def test_changed_compiler_identity_invalidates_resume(self):
        self.run_checker()
        self.version.write_text('Lean (version 4.35.0, test revision B)\n')
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')

    def test_changed_manifest_invalidates_resume(self):
        self.run_checker()
        (self.root / 'lake-manifest.json').write_text(
            '{"packages": [{"name": "test_dependency", "rev": "different"}]}\n')
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')

    def test_toolchain_file_digest_is_checked_beyond_stripped_pin_text(self):
        self.run_checker()
        pin = self.root / 'lean-toolchain'
        pin.write_text(pin.read_text() + '\n')
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')

    def test_manifest_presence_and_absence_invalidate_resume(self):
        self.run_checker()
        manifest = self.root / 'lake-manifest.json'
        manifest.unlink()
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')
        manifest.write_text('{"packages": []}\n')
        self.run_checker(resume=True)
        self.assert_fresh('Leaf', 'Bridge', 'Master')


if __name__ == '__main__':
    unittest.main()
