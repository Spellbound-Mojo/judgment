"""Store uses the shared construction implementation with its typed error boundary."""
from judgment_core import ConstructorWithError, DerivationsWithError
from .errors import StoreError

comptime Constructor = ConstructorWithError[StoreError]
comptime Derivations = DerivationsWithError[StoreError]
