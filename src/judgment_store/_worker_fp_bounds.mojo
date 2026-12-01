"""The audited fp runtime configuration that the owned-worker host accepts."""
from std.sys.info import CompilationTarget, is_64bit
from fp.effects.async_runtime import IORuntimeConfig


def _fp_config_eligible(config: IORuntimeConfig) -> Bool:
    """Check the pinned platform and complete audited configuration once."""
    comptime if not (CompilationTarget.is_linux() or CompilationTarget.is_macos()) or not is_64bit():
        return False
    if config.profile.is_work_stealing() or config.blocking_pool:
        return False
    if config.cancelation_check_threshold != 1 or config.auto_yield_threshold != 1024 or config.report_unhandled_fiber_errors:
        return False
    # fp itself ignores these fields for its implicit current-thread pool.
    # _run_wave supplies the single audited private pool for smaller caps.
    if config.max_blocking_threads < 1 or config.max_blocking_threads > 64 or config.blocking_idle_timeout.to_nanoseconds() != 60000000000:
        return False
    return True
