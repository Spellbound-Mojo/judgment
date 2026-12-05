"""Distribution bundles expose one coherent graph and exclude integration dependencies."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from package import EXTERNAL, installed_externals, write_bundle
from packages import build_packages
from source_dependencies import configuration


def externals():
    """Fixed installed runtime dependencies, independent of the environment."""
    return {dependency: dict(module=module, data=('artifact:' + module).encode(), license=b'license',
                             provenance=dict(version='1.0.2', build='b', url=f'https://channel/{dependency}.conda',
                                             sha256='archive'))
            for dependency, module in EXTERNAL.items()}


class BundleTests(unittest.TestCase):
    def test_default_and_optional_bundle_contents_and_reproducibility(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name in build_packages(with_store=True):
                (root / f'{name}.mojoc').write_bytes(('artifact:' + name).encode())
            (root / 'manifest.json').write_text(json.dumps({p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                                          for p in root.iterdir()}))
            for with_store in (False, True):
                with self.subTest(with_store=with_store):
                    archive = root / 'system.tar.gz'
                    kwargs = dict(version='test-version', toolchain='test-compiler', with_store=with_store,
                                  externals=externals())
                    write_bundle(root, archive, **kwargs)
                    before = archive.read_bytes()
                    write_bundle(root, archive, **kwargs)
                    self.assertEqual(archive.read_bytes(), before)
                    with tarfile.open(archive) as bundle:
                        names = set(bundle.getnames())
                        expected = {f'lib/mojo/{name}.mojoc' for name in ['apn_mojo', 'fp', *build_packages(with_store=with_store)]}
                        self.assertEqual({name for name in names if name.endswith('.mojoc')}, expected)
                        self.assertTrue({'licenses/apn_mojo/LICENSE', 'licenses/fp_mojo/LICENSE'} <= names)
                        manifest = json.load(bundle.extractfile('manifest.json'))
                        self.assertEqual(set(manifest['files']), names - {'manifest.json'})
                        for name, digest in manifest['files'].items():
                            self.assertEqual(hashlib.sha256(bundle.extractfile(name).read()).hexdigest(), digest)
                        self.assertEqual(manifest['optional_components'], ['judgment_store'] if with_store else [])
                        self.assertEqual(manifest['external_dependencies'],
                                         {dependency: external['provenance'] for dependency, external in externals().items()})
            partial = externals()
            del partial['fp_mojo']
            with self.assertRaisesRegex(ValueError, 'runtime dependencies'):
                write_bundle(root, archive, **{**kwargs, 'externals': partial})
            self.assertEqual(archive.read_bytes(), before)
            (root / 'scalar.mojoc').write_bytes(b'corrupt artifact')
            with self.assertRaisesRegex(ValueError, 'scalar'):
                write_bundle(root, archive, **kwargs)
            self.assertEqual(archive.read_bytes(), before)

    def test_missing_module_does_not_replace_an_existing_bundle(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            archive = root / 'system.tar.gz'
            archive.write_bytes(b'previous complete bundle')
            with self.assertRaises(FileNotFoundError):
                write_bundle(root, archive, version='test', toolchain='test', externals=externals())
            self.assertEqual(archive.read_bytes(), b'previous complete bundle')

    def test_installed_dependencies_are_checked_against_their_packages(self):
        with tempfile.TemporaryDirectory() as temporary:
            prefix = Path(temporary)
            (prefix / 'conda-meta').mkdir()
            (prefix / 'lib/mojo').mkdir(parents=True)
            for dependency, module in EXTERNAL.items():
                extracted = prefix / 'pkgs' / dependency
                (extracted / 'info/licenses').mkdir(parents=True)
                (extracted / 'info/licenses/LICENSE').write_bytes(b'license:' + dependency.encode())
                data = ('artifact:' + module).encode()
                (prefix / f'lib/mojo/{module}.mojoc').write_bytes(data)
                record = dict(version='1.0.2', build='b', url=f'https://channel/{dependency}.conda', sha256='archive',
                              extracted_package_dir=str(extracted),
                              paths_data=dict(paths=[dict(_path=f'lib/mojo/{module}.mojoc', sha256=hashlib.sha256(data).hexdigest())]))
                (prefix / f'conda-meta/{dependency}-1.0.2-b.json').write_text(json.dumps(record))
            (prefix / 'lib/mojo/fp.LICENSE').write_bytes(b'license:fp_mojo')
            provenance = {**configuration(),
                          'sha256': hashlib.sha256(b'artifact:fp').hexdigest(),
                          'license_sha256': hashlib.sha256(b'license:fp_mojo').hexdigest()}
            (prefix / 'lib/mojo/fp.source.json').write_text(json.dumps(provenance))
            found = installed_externals(prefix)
            self.assertEqual(found['fp_mojo']['license'], b'license:fp_mojo')
            self.assertEqual(found['apn_mojo']['provenance']['version'], '1.0.2')
            (prefix / 'lib/mojo/fp.mojoc').write_bytes(b'tampered')
            with self.assertRaisesRegex(SystemExit, 'checksum'):
                installed_externals(prefix)


if __name__ == '__main__':
    unittest.main()
