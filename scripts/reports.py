"""Atomic publication shared by verification entry points."""
import json
import os
from pathlib import Path
import tempfile


def write_report(path, data):
    """Replace a report atomically; a failed publication retains the previous snapshot."""
    if path is not None:
        path.parent.mkdir(parents=True, exist_ok=True)
        temporary = None
        try:
            with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent,
                                             prefix=f'.{path.name}.', delete=False) as output:
                temporary = Path(output.name)
                json.dump(data, output, indent=2)
                output.write('\n')
            os.replace(temporary, path)
        finally:
            if temporary is not None:
                temporary.unlink(missing_ok=True)
