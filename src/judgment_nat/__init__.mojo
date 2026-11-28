"""Natural numbers, induction, and primitive recursion by definitions (optional).

The package builds the construction of the natural numbers theory page in a
classical session through the kernel's public rules alone: a least closed
predicate, recursion from an impredicative graph and choice, the type
`nat.nat`, Peano's axioms, primitive recursive definitions, and arithmetic.
It adds no axiom and changes no kernel contract.
"""

from .errors import NatError, NatErrorKind
from ._rows import NatName
from ._dag_inputs import ClassicalInputs, recognize
from ._dag_theory import NatTheory, build_nat
from ._dag_primrec import Primrec, define_primrec
from ._dag_arithmetic import NatArithmetic, build_arithmetic
from ._dag_bridge import NatBridge, nat_bridge
