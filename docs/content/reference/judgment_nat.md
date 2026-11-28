# judgment_nat reference

The public API of the optional natural-number package: every name its
`__init__.mojo` exports, rendered from the sources' docstrings. The contract
is on the [natural numbers implementation page](judgment_nat.md) and the
mathematics on the [theory page](../theory/naturals.md). Build the package
with `pixi run build-nat`.

## Example

<!-- example: docs/examples/nat/primrec.mojo -->

## Classical inputs

<!-- api: src/judgment_nat/_dag_inputs.mojo ClassicalInputs -->

<!-- api: src/judgment_nat/_dag_inputs.mojo recognize -->

## The natural numbers

<!-- api: src/judgment_nat/_dag_theory.mojo build_nat -->

<!-- api: src/judgment_nat/_dag_theory.mojo NatTheory -->

<!-- api: src/judgment_nat/_rows.mojo NatName -->

## Primitive recursion and arithmetic

<!-- api: src/judgment_nat/_dag_primrec.mojo define_primrec -->

<!-- api: src/judgment_nat/_dag_primrec.mojo Primrec -->

<!-- api: src/judgment_nat/_dag_arithmetic.mojo build_arithmetic -->

<!-- api: src/judgment_nat/_dag_arithmetic.mojo NatArithmetic -->

## Bridges

<!-- api: src/judgment_nat/_dag_bridge.mojo nat_bridge -->

<!-- api: src/judgment_nat/_dag_bridge.mojo NatBridge -->

## Errors

<!-- api: src/judgment_nat/errors.mojo NatError -->

<!-- api: src/judgment_nat/errors.mojo NatErrorKind -->
