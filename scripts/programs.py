"""Compile and execute Mojo programs with separate stage results and one deadline."""
from typing import NamedTuple

from commands import Deadline, Result, run


class ProgramResult(NamedTuple):
    """Both stages; a cached executable has no compilation in this invocation."""
    compilation: Result | None
    execution: Result | None

    @property
    def compiled(self):
        return self.compilation is None or self.compilation.returncode == 0

    @property
    def returncode(self):
        return (self.execution if self.compiled else self.compilation).returncode

    @property
    def output(self):
        return (self.execution if self.compiled else self.compilation).output

    @property
    def compile_output(self):
        return self.compilation.output if self.compiled and self.compilation is not None else ''

    @property
    def seconds(self):
        return sum(stage.seconds for stage in (self.compilation, self.execution) if stage is not None)


def compile_program(source, binary, flags, deadline):
    """Compile to caller-owned storage and charge measured time to the shared deadline."""
    available = deadline.remaining()
    result = run(['mojo', 'build', *flags, str(source), '-o', str(binary)], deadline)
    # Also respect reported elapsed time when a command runner uses a simulated clock.
    deadline.constrain(available - result.seconds)
    return result


def execute_program(binary, deadline, compilation=None, *, arguments=(), env=None):
    """Execute only a successful build (or a cache hit), within the remaining time."""
    if compilation is not None and compilation.returncode != 0:
        return ProgramResult(compilation, None)
    options = {} if env is None else {'env': env}
    execution = run([str(binary), *arguments], deadline, **options) if deadline.remaining() > 0 else Result(None, '', 0.0)
    return ProgramResult(compilation, execution)


def build_and_run(source, binary, flags, timeout):
    """Compile and execute with one budget; callers own storage and acceptance policy."""
    deadline = Deadline(timeout)
    compilation = compile_program(source, binary, flags, deadline)
    return execute_program(binary, deadline, compilation)
