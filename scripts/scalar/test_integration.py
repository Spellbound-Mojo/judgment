"""Check Scalar's HOL model, bridges, classes, analysis and interpretation against judgment_mathlib.

The gates that read judgment_mathlib open the pinned format-2.2 library from
`JUDGMENT_MATHLIB` (or the default directory) with the Store's loader; `bridges`,
`classes` and `analysis` run over stand-in signatures. None runs Isabelle or reads
an article directly.
"""
import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from packages import ROOT

OUTPUT = ROOT / 'build/scalar-integration'
CHECKED_SOURCE = 'tests/scalar_tests/integration/test_checked_library.mojo'
CHECKED_CASES = ('sum_swap', 'native_families', 'h2_positive', 'h2_conversion', 'h2_full')
GATES = [
    ('model', 'tests/scalar_tests/integration/test_dag_model.mojo'),
    ('model_cases', 'tests/scalar_tests/integration/test_dag_model_cases.mojo'),
    ('bridges', 'tests/scalar_tests/integration/test_dag_bridge_targets.mojo'),
    ('classes', 'tests/scalar_tests/scalar/test_dag_model_classes.mojo'),
    ('analysis', 'tests/scalar_tests/integration/test_dag_analysis_targets.mojo'),
    *[(name, CHECKED_SOURCE) for name in CHECKED_CASES],
    ('scalar_library', 'tests/scalar_tests/integration/test_store_scalar_library.mojo'),
    ('library_reference', 'tests/scalar_tests/scalar/test_library_reference.mojo'),
]


def execution_steps(only):
    """Group selected native cases into one compile and one checked library load."""
    names = {name for name, _ in GATES}
    unknown = set(only) - names
    if unknown:
        raise ValueError('unknown integration case: ' + ', '.join(sorted(unknown)))
    selected = [entry for entry in GATES if not only or entry[0] in only]
    checked = [name for name, source in selected if source == CHECKED_SOURCE]
    steps = []
    for name, source in selected:
        if source == CHECKED_SOURCE:
            if any(step['source'] == CHECKED_SOURCE for step in steps):
                continue
            flags = [arg for case in CHECKED_CASES for arg in
                     ('-D', f'SCALAR_CHECK_{case.upper()}={int(case in checked)}')]
            steps.append(dict(name='checked_library', source=source, cases=checked, flags=flags))
        else:
            steps.append(dict(name=name, source=source, cases=[name], flags=[]))
    return steps


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--only', action='append', default=[], choices=[name for name, _ in GATES],
                        help='run only these cases (repeatable); native cases share one snapshot')
    parser.add_argument('--no-build', action='store_true', help='skip scripts/build.py --with-store')
    parser.add_argument('--plan', action='store_true', help='print the grouped execution plan without building or loading')
    args = parser.parse_args(argv)
    steps = execution_steps(args.only)
    if args.plan:
        print(json.dumps(steps, indent=2))
        return 0
    OUTPUT.mkdir(parents=True, exist_ok=True)
    report = dict(plan=steps, steps=[], passed=False)
    started = time.monotonic()

    def run(label, command, timeout=14400):
        began = time.monotonic()
        with (OUTPUT / (label + '.log')).open('w') as log:
            result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, timeout=timeout)
        report['steps'].append(dict(name=label, seconds=round(time.monotonic() - began, 1), returncode=result.returncode))
        if result.returncode:
            print('FAIL ' + label + ' (see ' + str(OUTPUT / (label + '.log')) + ')', flush=True)
            raise SystemExit(1)
        print('PASS ' + label, flush=True)

    try:
        if not args.no_build:
            run('build', [sys.executable, 'scripts/build.py', '--with-store'])
        for step in steps:
            gate, source = step['name'], step['source']
            executable = OUTPUT / gate
            optimization = '-O3' if gate == 'library_reference' else '-O1'
            run('compile-' + gate, ['mojo', 'build', optimization, '-I', 'build', '-I', 'tests',
                                    *step['flags'], source, '-o', str(executable)])
            run(gate, [str(executable)])
        report['passed'] = True
    finally:
        report['seconds'] = round(time.monotonic() - started, 1)
        (OUTPUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
