"""Include maintained examples and source downloads; read versions for the theme."""
from pathlib import Path
import re
import sys
import tomllib

from mkdocs.structure.files import File

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
from docs_contract import EXAMPLES, audit_docs, render_markdown
from docs_python_api import python_api


def on_config(config):
    # The released version and the supported Mojo series come from pixi.toml.
    pixi = tomllib.loads((ROOT / 'pixi.toml').read_text())
    mojo = re.match(r'[=<>~^ ]*(\d+\.\d+)', pixi['dependencies']['mojo'])
    config.extra['version'] = pixi['workspace']['version']
    config.extra['mojo'] = mojo[1]
    return config


def on_pre_build(config):
    # A serving process rebuilds when bindings change; do not retain an old API inventory.
    python_api.cache_clear()
    audit_docs()


def on_files(files, config):
    sources = (list((ROOT / 'src').rglob('*.mojo')) + list(EXAMPLES.rglob('*.mojo'))
               + list((EXAMPLES / 'python').rglob('*.py')))
    for path in sorted(sources):
        files.append(File.generated(config, 'downloads/' + path.relative_to(ROOT).as_posix(), abs_src_path=str(path)))
    library = ROOT / 'docs/examples/scalar/library.md'
    if library.is_file():
        files.append(File.generated(config, 'scalar/reference/library.md', abs_src_path=str(library)))
    return files


def on_page_markdown(markdown, page, config, files):
    return render_markdown(markdown, page.file.src_uri)
