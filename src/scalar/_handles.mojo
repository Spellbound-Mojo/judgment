"""Scalar's ordered role catalogs: the primitive operations, elementary functions, and cut functions.

Names identify roles, never a lookup in a later theory; the order controls construction.
"""


def _primitive_names() -> List[String]:
    """The seventeen primitive operations in order; a primitive's tag is its position plus one."""
    return ["zero", "one", "plus", "times", "neg", "inv", "pow", "finite", "real", "lt", "le", "indet", "cinf", "dinf", "imag", "exp", "log"]


def _elementary_names() -> List[String]:
    return ["sin", "cos", "sinh", "cosh", "tan", "cot", "sec", "csc", "tanh", "coth", "sech", "csch", "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch"]


def _cut_names() -> List[String]:
    return ["log", "sqrt", "arcsin", "arccos", "arctan", "arccot", "arcsec", "arccsc", "arcsinh", "arccosh", "arctanh", "arccoth", "arcsech", "arccsch"]
