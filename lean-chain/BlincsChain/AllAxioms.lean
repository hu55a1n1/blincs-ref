import BlincsRef
import BlincsSecurity
import BlincsChain.Rust
import BlincsChain.Security
import BlincsChain.HashModel

/-! # The axioms of all declarations

The command `#check_project_axioms` reads each declaration of the project modules: the
specification, the BLAKE3 specification, the translation and its proofs, the security proof and
its link, and this package. It fails when a declaration depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. An incomplete proof depends on the axiom `sorryAx`, thus the
command fails for it too. The build of this package runs the command. -/

open Lean Elab Command in
/-- Fails if a declaration of the project modules depends on an axiom outside the standard three. -/
elab "#check_project_axioms" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List String := ["Blincs", "Blake3", "S1_Formal", "SlincsV2"]
  let mut checked : Nat := 0
  let mut failures : Array MessageData := #[]
  for (n, _ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let root := env.header.moduleNames[idx.toNat]!.getRoot.toString
    unless roots.any (fun p => root.startsWith p) do continue
    checked := checked + 1
    let axioms ← liftCoreM (collectAxioms n)
    let extra := axioms.toList.filter (!standard.contains ·)
    unless extra.isEmpty do failures := failures.push m!"{n} depends on {extra}"
  if checked < 1000 then throwError "the command found only {checked} declarations"
  unless failures.isEmpty do
    throwError "declarations with other axioms:{indentD (MessageData.joinSep failures.toList Format.line)}"

#check_project_axioms
