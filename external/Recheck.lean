import Lean
import Lean.Replay

/-!
Replay the dependency closure of the public theorems. Collect the
dependencies by reading constants, then give them to a separate kernel
environment. In particular, do not preload the arithmetic export as a
trusted import. Include all constructors of every inductive family.
-/
open Lean

private def report (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def roots : Array Name :=
  #[`ES.elekes_szabo, `ES.coloredComponents, `ES.geometricRelativePoints,
    `ES.numberFieldES, `ES.integerES, `ES.unrestricted,
    `ES.Sharp.surface, `ES.Sharp.lower_bound, `ES.Sharp.defeats_smaller_exponent,
    `ES.groupType_iff_biholomorphic, `ES.groupType_iff_dvd_traceCurvature,
    `ES.sampling_chains, `ES.Power.oriented_power_cover, `ES.mixed_iff_planeIndex,
    `ES.groupType_of_no_mixed, `ES.Sheet.coloring, `ES.geometricComponents,
    `ES.arithmeticCover, `ER.Project04.restrictGT, `ES.relativePoints,
    `ES.Square.groupType, `ES.Square.mixed, `ES.squareDirect, `ES.squareDifferences,
    `ES.Square.numberField_pairs_bound, `ES.Square.rational_pairs_bound,
    `ES.Square.integer_pairs_bound, `ExpectedNumberFieldBound, `ExpectedIntegerBound]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless args == ["--empty"] do throw <| IO.userError "usage: recheck --empty"
  let empty := true
  let base ← mkEmptyEnvironment
  let src ← importModules #[{module := `Expected}, {module := `Manuscript}] {} 0
  for n in roots do
    if base.contains n then throw <| IO.userError s!"Unexpected existing target {n}"
  let mut todo := roots
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut found : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if base.contains n || fresh.contains n then continue
    let some ci := src.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Unsafe or partial declaration {n}"
    if let .axiomInfo _ := ci then
      if !empty || !#[`propext, `Classical.choice, `Quot.sound].contains n then
        throw <| IO.userError s!"Unexpected axiom {n}"
      found := found.insert n
    fresh := fresh.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      todo := todo.push dep
    if let .inductInfo v := ci then
      todo := todo ++ v.all.toArray ++ v.ctors.toArray
  report s!"Lean {Lean.versionString}, empty base = {empty}"
  report s!"Replaying {fresh.size} declarations, explicit axioms added: {found.toList}"
  let k ← base.toKernelEnv.replay fresh
  for n in roots do
    if n == `ExpectedNumberFieldBound || n == `ExpectedIntegerBound then continue
    let some (.thmInfo th) := k.find? n | throw <| IO.userError s!"Expected a theorem: {n}"
    unless th.levelParams.isEmpty do throw <| IO.userError s!"Unexpected level parameters: {n}"
    report s!"Kernel checked {n}"
  for (n, expected) in [(`ES.numberFieldES, `ExpectedNumberFieldBound),
                        (`ES.integerES, `ExpectedIntegerBound)] do
    let check : Declaration := .thmDecl {
      name := `verifiedResult, type := mkConst expected
      value := mkConst n, levelParams := [] }
    match k.addDeclCore 0 0 check (cancelTk? := none) with
    | .error _ => throw <| IO.userError s!"The statement does not match {n}"
    | .ok _ => report s!"Kernel checked {n} : {expected}"
