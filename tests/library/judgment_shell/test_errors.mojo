"""Exercise library errors and stateless checker refusal conversion (L1.1)."""

from judgment_core import CheckFail, ErrorKind, KernelError, Refusal, RefusalKind
from termbank import BankError, BankErrorKind, Budget
from judgment_shell.errors import _charge, _classified_error, _is_limit, _kernel_error
from judgment_shell import LibError, LibErrorKind, from_refusal

from library.support.check import Checker


def local_failure(kind: LibErrorKind) raises LibError:
    """Raise a library-originated error through a typed boundary."""
    raise LibError(kind, "library failure")


def check_local_errors(mut c: Checker):
    """Keep library failures distinct from kernel refusals."""
    var kinds: List[LibErrorKind] = [
        LibErrorKind.SHAPE, LibErrorKind.NO_MATCH, LibErrorKind.LIMIT,
        LibErrorKind.WRONG_KERNEL, LibErrorKind.UNSUPPORTED, LibErrorKind.FORMAT,
    ]
    var names: List[String] = ["SHAPE", "NO_MATCH", "LIMIT", "WRONG_KERNEL", "UNSUPPORTED", "FORMAT"]
    for i in range(len(kinds)):
        var kind = kinds[i]
        c.check(kind != LibErrorKind.KERNEL, "library kind differs from KERNEL")
        for j in range(i):
            c.check(kind != kinds[j], "library kinds are distinct")
        try:
            local_failure(kind)
            c.check(False, "local_failure must raise")
        except error:
            c.check(error.kind == kind, "local kind survives raise and catch")
            c.check(error.message == "library failure", "local message survives raise and catch")
            c.check(not error.refusal, "library error has no checker row")
            c.check(not error.kernel_kind, "local error carries no kernel kind")
            c.check(String(error) == String(names[i], ": library failure"), "local error is readable")


def check_stateless_conversion(mut c: Checker):
    for kind in [RefusalKind.MISMATCH, RefusalKind.LIMIT, RefusalKind.CAPACITY, RefusalKind.STORAGE]:
        var original = Refusal(kind, 4294967303, 17, 73, 4)
        var error = from_refusal(original)
        var annotated = error._with_message("while checking a law")
        var copy = annotated.copy()
        c.check(copy.kind == LibErrorKind.KERNEL and Bool(copy.refusal), "typed checker failure")
        if copy.refusal:
            var actual = copy.refusal.value()
            c.check(actual.kind == kind and actual.row == original.row and actual.tag == original.tag and
                    actual.detail == original.detail and actual.operand == original.operand, "every checker field survives")
        c.check(copy.message == "while checking a law" and error.message == String(original), "context preserves the cause")


def check_context_and_charge(mut c: Checker):
    var b = Budget(3)
    try:
        _charge["traversal work: ", True](b, 2)
        _charge["traversal work: ", True](b, 2)
        c.check(False, "unpayable work must raise")
    except error:
        c.check(error.kind == LibErrorKind.LIMIT, "typed budget exhaustion")
        c.check(error.message == "traversal work: LIMIT: budget exhausted: needs 2, has 1", "context kept")
    c.check(b.remaining == 1, "failed charge neither subtracts nor refunds earlier work")
    var source = Refusal(RefusalKind.STORAGE, 4294967303, 17, 73, 4)
    var annotated = _kernel_error("reading: ", source)
    var nested = _kernel_error("outer: ", annotated)
    c.check(Bool(nested.refusal) and nested.refusal.value().row == source.row, "typed row survives nested context")
    var kernel = _kernel_error("checking: ", KernelError(ErrorKind.CAPACITY, "LIMIT is only text here"))
    c.check(kernel.kernel_kind.value() == ErrorKind.CAPACITY, "typed cause decides the kind")
    var failed = _kernel_error("term: ", CheckFail(RefusalKind.LIMIT, 7, 11))
    c.check(failed.kind == LibErrorKind.KERNEL and failed.kernel_kind.value() == ErrorKind.LIMIT and Bool(failed.check_fail), "typed term refusal retained")
    var storage = _kernel_error("term: ", CheckFail(RefusalKind.STORAGE, 13, 19))
    c.check(storage.kind == LibErrorKind.KERNEL and storage.kernel_kind.value() == ErrorKind.STORAGE,
            "typed check failures keep their original wrapper classification")
    c.check(failed.check_fail.value().detail == 7 and failed.check_fail.value().operand == 11, "term coordinates retained")


def check_typed_construction(mut c: Checker):
    var bank = LibError(BankError(BankErrorKind.CAPACITY, "LIMIT: a name is already declared"))
    c.check(bank.kind == LibErrorKind.KERNEL and bank.kernel_kind.value() == ErrorKind.CAPACITY,
            "capacity keeps its typed kind despite misleading text")
    c.check(not _is_limit(bank), "Shell capacity is not work exhaustion")
    var term = LibError(CheckFail(RefusalKind.SCOPE, 9, 11))
    c.check(term._is_context_scope() and term.check_fail.value().operand == 11, "scope decisions use checker fields")
    var source = Refusal(RefusalKind.LIMIT, 4294967303, 17, 73, 4)
    var limited = _classified_error(from_refusal(source), LibErrorKind.LIMIT, "checking after rollback")
    c.check(_is_limit(limited) and limited.refusal.value().row == source.row
            and limited.refusal.value().detail == source.detail and limited.refusal.value().operand == source.operand,
            "operation classification preserves every checker coordinate")
    var missing = Dict[String, Int]()
    try:
        _ = missing["LIMIT: is already declared"]
        c.check(False, "missing lookup must fail")
    except error:
        var cause = _kernel_error("lookup: ", error)
        c.check(not _is_limit(cause) and not cause.kernel_kind, "lookup key text cannot invent a kernel kind")


def main() raises:
    var c = Checker("errors")
    check_typed_construction(c)
    check_context_and_charge(c)
    check_local_errors(c)
    check_stateless_conversion(c)
    c.finish()
