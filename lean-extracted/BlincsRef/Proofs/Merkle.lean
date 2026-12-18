import BlincsRef.Funs
import Blincs.Merkle

/-! # `merkle::is_sibling`

The Rust function is `is_sibling` in `src/merkle.rs`. `Blincs.authPath` in
`lean/Blincs/Merkle.lean` takes the node with index `(leaf >>> j) ^^^ 1` at each height `j`. -/

open Aeneas Aeneas.Std Result

namespace blincs_ref

/-- `is_sibling(leaf, height, index)` is true for the index that `Blincs.authPath` reads at
`height`, and only for that index. -/
@[step]
theorem merkle.is_sibling.spec (leaf height index : U32) (h : height.val < 32) :
    merkle.is_sibling leaf height index
      ⦃ b => b = decide (index.val = (leaf.val >>> height.val) ^^^ 1) ⦄ := by
  unfold merkle.is_sibling
  step*

end blincs_ref
