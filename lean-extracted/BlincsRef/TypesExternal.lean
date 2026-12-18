-- [blincs_ref]: external types.
-- This file is hand-written. It gives a model for each type of TypesExternal_Template.lean.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-- [core::array::iter::IntoIter]
    Model: the items that the iterator did not give yet, in order. -/
@[rust_type "core::array::iter::IntoIter"]
structure core.array.iter.IntoIter (T : Type u) (N : Std.Usize) where
  items : List T

/-- [subtle::Choice]
    Model: a `Bool`. The Rust type holds a `u8` that is 0 or 1. -/
@[reducible, rust_type "subtle::Choice"]
def subtle.Choice : Type := Bool

/-- [zeroize::Zeroizing]
    Model: the wrapped value. The Rust type adds only a zero-fill on drop. -/
@[reducible, rust_type "zeroize::Zeroizing"]
def zeroize.Zeroizing (Z : Type u) : Type u := Z

/-- [signature::error::Error]
    Model: a type with one value. The Rust type gives no information about the cause to the
    code of this crate. -/
@[reducible, rust_type "signature::error::Error"]
def signature.error.Error : Type := Unit
