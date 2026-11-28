"""The extended complex scalar profile built over `Session` and `Snapshot`.

The profile provides a four-case scalar carrier, field and order reasoning,
and conservative definitions and laws for elementary complex functions.
"""
from ._dag_api import (
    LibraryIndex, ModelTheory, ProfileLevel, PolyTheory, Reified, ScalarAtom, ScalarLibrary, ScalarProfile,
    ScalarRelation, TransferResult, build_analysis, build_bridges, build_classical, build_classes,
    build_library, build_model, build_scalar, build_scalar_poly, class_split, decide, default_context,
    evaluate, identity, is_generic, literal_facts, refute, reify, session, to_guard, transfer,
)
from ._dag_class_split import ClassCase
from ._dag_natives import NativeNames
from ._dag_numeric_api import ExactPoint, FilterVerdict
from ._filter_core import FilterConfig
from ._numeric_types import ExactValue, GuardDecision, InfiniteClass, NumericValue
