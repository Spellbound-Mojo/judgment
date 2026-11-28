"""Build generations publish all files together and leave pinned readers stable."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from artifacts import GenerationStore, package_key, pin
import compilation


class ArtifactsTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.output = Path(self.temp.name) / 'build'

    def publish(self, value):
        with GenerationStore(self.output) as store:
            for extension in ('mojoc', 'stamp', 'docstrings'):
                (store.stage / f'p.{extension}').write_text(value)
            return store.publish()

    def test_pin_keeps_package_and_metadata_from_one_generation(self):
        old = self.publish('old')
        new = self.publish('new')
        self.assertNotEqual(old, new)
        self.assertEqual(pin(self.output, ['p']), new)
        for extension in ('mojoc', 'stamp', 'docstrings'):
            self.assertEqual((old / f'p.{extension}').read_text(), 'old')
            self.assertEqual((self.output / f'p.{extension}').read_text(), 'new')

    def test_failed_build_leaves_previous_generation_and_diagnostics(self):
        old = self.publish('old')
        with self.assertRaises(RuntimeError), GenerationStore(self.output) as store:
            (store.stage / 'p.mojoc').write_text('partial')
            raise RuntimeError('compiler failed')
        self.assertEqual(pin(self.output, ['p']), old)
        self.assertEqual((self.output / 'p.docstrings').read_text(), 'old')

    def test_incomplete_publication_and_missing_packages_fail(self):
        with GenerationStore(self.output) as store:
            (store.stage / 'p.mojoc').write_text('partial')
            with self.assertRaises(ValueError):
                store.publish()
        self.publish('ok')
        with self.assertRaises(SystemExit):
            pin(self.output, ['q'])

    def test_every_required_sidecar_is_checked_by_reader_and_writer(self):
        import json
        for missing in ('stamp', 'docstrings'):
            with self.subTest(missing=missing), GenerationStore(self.output) as store:
                for extension in ('mojoc', 'stamp', 'docstrings'):
                    if extension != missing:
                        (store.stage / f'p.{extension}').write_text('ok')
                with self.assertRaisesRegex(ValueError, 'incomplete package metadata'):
                    store.publish()
            generation = self.publish('ok')
            manifest_path = generation / 'manifest.json'
            manifest = json.loads(manifest_path.read_text())
            del manifest[f'p.{missing}']
            manifest_path.write_text(json.dumps(manifest))
            with self.assertRaisesRegex(SystemExit, 'metadata is incomplete'):
                pin(self.output, verify=False)

    def test_reuse_preserves_optional_provenance_and_rejects_corrupt_sidecars(self):
        for provenance in (None, 'pinned-commit\n'):
            for damaged in ('mojoc', 'stamp', 'docstrings', 'commit'):
                if damaged == 'commit' and provenance is None:
                    continue
                with self.subTest(provenance=provenance, damaged=damaged):
                    with GenerationStore(self.output) as store:
                        for extension in ('mojoc', 'stamp', 'docstrings'):
                            (store.stage / f'p.{extension}').write_text('key\n')
                        if provenance is not None:
                            (store.stage / 'p.commit').write_text(provenance)
                        generation = store.publish()
                    with GenerationStore(self.output) as store:
                        self.assertTrue(store.reuse('p', 'key'))
                        expected = {'p.mojoc', 'p.stamp', 'p.docstrings'}
                        if provenance is not None:
                            expected.add('p.commit')
                            self.assertEqual((store.stage / 'p.commit').read_text(), provenance)
                        self.assertEqual({p.name for p in store.stage.iterdir()}, expected)
                    (generation / f'p.{damaged}').write_text('corrupt')
                    with GenerationStore(self.output) as store:
                        self.assertFalse(store.reuse('p', 'key'))
                        self.assertEqual(list(store.stage.iterdir()), [])

    def test_empty_generation_cannot_be_published(self):
        with GenerationStore(self.output) as store:
            with self.assertRaisesRegex(ValueError, 'incomplete package metadata'):
                store.publish()

    def test_required_provenance_cannot_be_omitted_from_manifest(self):
        import json
        from artifacts import complete_metadata
        for suffix in ('commit', 'distribution'):
            with self.subTest(suffix=suffix), GenerationStore(self.output) as store:
                (store.stage / 'p.mojoc').write_text('compiled')
                complete_metadata(store.stage, 'p', key='key', docs='', **{suffix: 'provenance'})
                generation = store.publish()
            manifest_path = generation / 'manifest.json'
            manifest = json.loads(manifest_path.read_text())
            del manifest[f'p.{suffix}']
            manifest_path.write_text(json.dumps(manifest))
            with GenerationStore(self.output) as store:
                self.assertFalse(store.reuse('p', 'key', required=(suffix,)))
                self.assertEqual(list(store.stage.iterdir()), [])

    def test_repaired_artifact_never_reuses_a_corrupt_existing_generation(self):
        old = self.publish('good')
        (old / 'p.mojoc').write_text('corrupt')
        with self.assertRaises(SystemExit):
            pin(self.output, ['p'])
        new = self.publish('good')
        self.assertNotEqual(old, new)
        self.assertEqual((pin(self.output, ['p']) / 'p.mojoc').read_text(), 'good')
        self.assertEqual((old / 'p.mojoc').read_text(), 'corrupt')

    def test_corrupt_generation_manifest_is_rebuilt_without_overwriting_readers(self):
        old = self.publish('good')
        (old / 'manifest.json').write_text('{}')
        with self.assertRaises(SystemExit):
            pin(self.output, ['p'])
        new = self.publish('good')
        self.assertNotEqual(old, new)
        self.assertEqual(pin(self.output, ['p']), new)
        self.assertEqual((old / 'manifest.json').read_text(), '{}')

    def test_source_snapshot_rejects_unhashed_extra_modules(self):
        with GenerationStore(self.output) as store:
            sources = [('__init__.mojo', b'original')]
            old = store.snapshot('p', sources)
            (old / 'extra.mojo').write_text('unhashed')
            new = store.snapshot('p', sources)
            self.assertNotEqual(old, new)
            self.assertEqual([p.name for p in new.iterdir()], ['__init__.mojo'])
            self.assertEqual((old / 'extra.mojo').read_text(), 'unhashed')

    def test_toolchain_flags_sources_and_dependencies_are_all_inputs(self):
        base = dict(toolchain='mojo-a', flags=['x'], sources=[('src/p.mojo', b'a')], dependencies=['dep-a'])
        key = package_key(**base)
        for name, value in [('toolchain', 'mojo-b'), ('flags', ['y']), ('sources', [('src/p.mojo', b'b')]), ('dependencies', ['dep-b'])]:
            self.assertNotEqual(key, package_key(**{**base, name: value}))


class BuildTransactionTests(unittest.TestCase):
    def setUp(self):
        from unittest.mock import patch
        import build
        from commands import Result
        self.build = build
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / 'src' / 'p' / '__init__.mojo'
        self.source.parent.mkdir(parents=True)
        self.source.write_text('first')
        self.output = self.root / 'build'
        self.compiles = 0
        self.mutate = False
        self.fail = False
        self.warning = ''

        def compile(cmd):
            self.compiles += 1
            output = Path(cmd[cmd.index('-o') + 1])
            source = Path(cmd[cmd.index('-o') - 1]) / '__init__.mojo'
            self.assertNotEqual(source, self.source)
            output.write_text(source.read_text())
            if self.mutate:
                self.source.write_text('edited while compiling')
            message = f'{source}:1:1: warning: {self.warning}\n' if self.warning else ''
            return Result(1 if self.fail else 0, message, 0.01)

        for target, value in [('ROOT', self.root), ('build_packages', lambda **kwargs: ['p']),
                              ('toolchain_identity', lambda: 'compiler-v1')]:
            patcher = patch.object(build, target, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        compiler = patch.object(compilation, 'run', compile)
        compiler.start()
        self.addCleanup(compiler.stop)

    def test_noop_reuses_and_toolchain_change_rebuilds(self):
        from unittest.mock import patch
        first = self.build.build(self.output)
        self.assertEqual(self.build.build(self.output), first)
        self.assertEqual(self.compiles, 1)
        with patch.object(self.build, 'toolchain_identity', return_value='compiler-v2'):
            self.build.build(self.output)
        self.assertEqual(self.compiles, 2)

    def test_build_and_docstrings_preserve_pinned_observations(self):
        from unittest.mock import patch
        import check_docstrings
        from mojo_dependencies import Fingerprints
        first = self.build.build(self.output)
        fingerprints = Fingerprints()
        before = {path: fingerprints.read(path)[0] for path in first.iterdir()}
        self.build.build(self.output)
        with patch.object(check_docstrings, 'ROOT', self.root), patch.object(check_docstrings, 'build_packages', return_value=['p']), patch.object(sys, 'argv', ['check_docstrings']):
            self.assertEqual(check_docstrings.main(), 0)
        self.assertEqual(before, {path: fingerprints.read(path)[0] for path in first.iterdir()})
        self.source.write_text('changed')
        second = self.build.build(self.output)
        self.assertNotEqual(first, second)
        self.assertEqual(before, {path: fingerprints.read(path)[0] for path in first.iterdir()})
        self.assertNotEqual(fingerprints.read(first / 'p.mojoc')[2], fingerprints.read(second / 'p.mojoc')[2])

    def test_package_build_uses_graph_not_every_earlier_artifact(self):
        from unittest.mock import patch
        from commands import Result
        import packages
        for name in ('a', 'b', 'c'):
            folder = self.root / 'src' / name
            folder.mkdir()
            (folder / '__init__.mojo').write_text(name)
        compiled = []
        def compile(cmd):
            source = Path(cmd[cmd.index('-o') - 1])
            compiled.append(source.name)
            Path(cmd[cmd.index('-o') + 1]).write_text((source / '__init__.mojo').read_text())
            return Result(0, '', 0)
        with patch.object(self.build, 'build_packages', return_value=['a', 'b', 'c']), patch.object(packages, 'GRAPH', {'a': set(), 'b': set(), 'c': {'a'}}), patch.object(compilation, 'run', side_effect=compile):
            self.build.build(self.output)
            self.assertEqual(compiled, ['a', 'b', 'c'])
            compiled.clear()
            (self.root / 'src/b/__init__.mojo').write_text('b edited')
            self.build.build(self.output)
            self.assertEqual(compiled, ['b'])
            compiled.clear()
            (self.root / 'src/a/__init__.mojo').write_text('a edited')
            self.build.build(self.output)
            self.assertEqual(compiled, ['a', 'c'])

    def test_source_edit_during_build_does_not_publish(self):
        old = self.build.build(self.output)
        self.source.write_text('second')
        self.mutate = True
        with self.assertRaisesRegex(SystemExit, 'Sources changed'):
            self.build.build(self.output)
        self.assertEqual(pin(self.output), old)
        self.assertEqual((old / 'p.mojoc').read_text(), 'first')

    def test_failed_compiler_does_not_publish(self):
        old = self.build.build(self.output)
        self.source.write_text('second')
        self.fail = True
        with self.assertRaises(SystemExit):
            self.build.build(self.output)
        self.assertEqual(pin(self.output), old)

    def test_warning_rejection_keeps_previous_generation(self):
        old = self.build.build(self.output)
        self.source.write_text('second')
        self.warning = 'unexpected compiler warning'
        with self.assertRaisesRegex(SystemExit, 'warned'):
            self.build.build(self.output)
        self.assertEqual(pin(self.output), old)

    def test_docstring_metadata_uses_repository_paths_and_force_compiles(self):
        self.warning = "public symbol 'f' is missing a doc string"
        first = self.build.build(self.output)
        self.assertEqual((first / 'p.docstrings').read_text(), "src/p/__init__.mojo:1: public symbol 'f' is missing a doc string\n")
        self.assertEqual(self.build.build(self.output, force=True), first)
        self.assertEqual(self.compiles, 2)

    def test_concurrent_builds_serialize_and_share_complete_artifacts(self):
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = [pool.submit(self.build.build, self.output) for _ in range(2)]
            results = [f.result(timeout=5) for f in futures]
        self.assertEqual(results[0], results[1])
        self.assertEqual(self.compiles, 1)


if __name__ == '__main__':
    unittest.main()
