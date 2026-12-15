import ES

open Lean

-- Check the actual dependencies, including all the supporting modules.
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let mut roots : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    let mod := m.module
    if !((`ER).isPrefixOf mod) && !((`ES).isPrefixOf mod) && mod != `Statements.UniformBombieriLang then
      continue
    roots := roots.insert mod
    for n in data.constNames, ci in data.constants do
      checked := checked + 1
      if ci.isTheorem then thms := thms + 1
      for ax in ← Lean.collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unapproved axiom {ax} in {n}"
  if checked == 0 then throwError "No declarations found"
  logInfo m!"Dependency audit passed for {checked} declarations ({thms} theorem declarations, including generated ones) in {roots.toList.length} modules."


#print ES.NumberFieldES
#print ES.IntegerES
#print ES.PairBound
#print ES.Surface
#print ES.GroupType
#print ES.BiholomorphicGroupType
#print ES.Sheet.Transfers
#print ES.Inputs
#check ES.Power.oriented_power_cover
#check ES.sampling_chains
#check ES.relative_points
#check ES.sheet_transfer
#check ES.Inputs.numberField
#check ES.Inputs.integer
#check ES.Inputs.unrestricted
#print axioms ES.groupType_iff_biholomorphic
#print axioms ES.groupType_iff_dvd_traceCurvature
#print axioms ES.mixed_iff_planeIndex
#print axioms ES.Sharp.surface
#print axioms ES.Sharp.lower_bound
#print axioms ES.Sharp.defeats_smaller_exponent
#print axioms ES.sampling_chains
#print axioms ES.Power.oriented_power_cover
#print axioms ES.groupType_of_no_mixed
#print axioms ES.mixed_of_non_group
#print axioms ES.Inertia.glue_sheets
#check ES.Sheet.coloring
#print axioms ES.Sheet.coloring
#print axioms ES.Sheet.same_prime
#print axioms ES.Sheet.specialize_ideal
#print axioms ES.Sheet.ideal_minimal
#print axioms ES.every_sheet_components
#print axioms ES.Deform.all_components
#print axioms ES.sheet_transfer
#print axioms ES.arithmetic_input
#print axioms ES.Family.relative
#print axioms ES.relative_points
#print axioms ES.geometric_relative_points
#print axioms ES.geometricGT_iff
#print axioms ES.Inputs.numberField
#print axioms ES.Inputs.integer
#print axioms ES.Inputs.unrestricted
#print axioms ES.Square.groupType
#print axioms ES.Square.mixed
#print axioms ES.Square.pairBound

-- Identify which local files enter the term. Include private declarations,
-- and do not follow dependencies back into Mathlib (it cannot import ES or ER).
run_cmd do
  let env ← getEnv
  let mut modules : Std.HashMap Name Name := {}
  let mut all : NameSet := {}
  for m in env.header.modules, data in env.header.moduleData do
    if !(`ER).isPrefixOf m.module && !(`ES).isPrefixOf m.module && m.module != `Statements.UniformBombieriLang then
      continue
    for n in data.constNames do
      modules := modules.insert n m.module
      all := all.insert m.module
  for target in [``ES.Inputs.numberField, ``ES.Inputs.unrestricted] do
    let mut used : NameSet := {}
    let mut seen : NameSet := {}
    let mut queue := #[target]
    for _ in [:modules.size + 1] do
      if queue.isEmpty then break
      let n := queue.back!
      queue := queue.pop
      let some ci := env.find? n | throwError "missing {n}"
      let some m := modules[n]? | throwError "not local: {n}"
      used := used.insert m
      seen := seen.insert n
      for dep in ci.getUsedConstantsAsSet do
        if modules.contains dep && !seen.contains dep then
          seen := seen.insert dep
          queue := queue.push dep
    unless queue.isEmpty do throwError "incomplete traversal"
    logInfo m!"Local module dependencies of {target}: {used.toList}"
    logInfo m!"Modules reached by {target}: {used.toList.length} of {all.toList.length}"
