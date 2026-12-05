"""Pinned source installation retains provenance and repairs interrupted outputs."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
import source_dependencies as deps
import compilation
from commands import Result


class SourceDependencies(unittest.TestCase):
    def test_checkout_is_exact_and_rejects_ignored_source(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            upstream = root / 'upstream'
            upstream.mkdir()
            deps.git(upstream, 'init', '-q')
            (upstream / '.gitignore').write_text('ignored.mojo\n')
            (upstream / 'source.mojo').write_text('source')
            deps.git(upstream, 'add', '.')
            deps.git(upstream, '-c', 'user.name=Test', '-c', 'user.email=test@example.com',
                     'commit', '-qm', 'source')
            pin = dict(repository=str(upstream), revision=deps.git(upstream, 'rev-parse', 'HEAD'))
            cache = root / 'cache'
            cache.mkdir()
            selected = deps.checkout(pin, cache)
            self.assertEqual(selected, deps.checkout(pin, cache))
            (selected / 'ignored.mojo').write_text('injected compiler input')
            with self.assertRaisesRegex(SystemExit, 'local changes'):
                deps.checkout(pin, cache)

    def test_activation_reuses_compilation_repairs_output_and_checks_provenance(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            prefix = root / 'environment'
            source = root / 'source'
            (source / 'src/fp').mkdir(parents=True)
            (source / 'src/fp/__init__.mojo').write_text('pinned source')
            (source / 'LICENSE').write_text('license')
            pin = deps.configuration()
            compiles = []

            def compile_command(command):
                compiles.append(command)
                Path(command[-1]).write_bytes(b'compiled fp')
                return Result(0, '', 0)

            with patch.object(deps, 'configuration', return_value=pin), \
                    patch.object(deps, 'checkout', return_value=source), \
                    patch.object(deps, 'toolchain_identity', return_value='compiler'), \
                    patch.object(subprocess, 'check_output', return_value=pin['compiler']), \
                    patch.object(compilation, 'run', side_effect=compile_command):
                deps.install(prefix, root)
                deps.install(prefix, root)
                self.assertEqual(len(compiles), 1)
                self.assertEqual(deps.source_external(prefix)['provenance']['revision'], pin['revision'])
                (prefix / 'lib/mojo/fp.mojoc').write_bytes(b'interrupted publication')
                with self.assertRaisesRegex(SystemExit, 'checksum'):
                    deps.source_external(prefix)
                deps.install(prefix, root)
                self.assertEqual(len(compiles), 1)
                self.assertEqual(deps.source_external(prefix)['data'], b'compiled fp')
                metadata = prefix / 'lib/mojo/fp.source.json'
                changed = json.loads(metadata.read_text())
                changed['revision'] = '0' * 40
                metadata.write_text(json.dumps(changed))
                with self.assertRaisesRegex(SystemExit, 'revision'):
                    deps.source_external(prefix)


if __name__ == '__main__':
    unittest.main()
