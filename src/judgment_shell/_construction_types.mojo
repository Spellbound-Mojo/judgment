"""Construction in Shell preserves typed failures through authoring and rollback."""

from judgment_core import ConstructorWithError
from .errors import LibError

comptime Constructor = ConstructorWithError[LibError]
