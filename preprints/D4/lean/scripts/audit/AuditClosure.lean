import Lean

/-! Check each stored declaration in each requested module. Independent
modules can generate equation theorems with the same name and type.
Consult the ordinary name-based report and also inspect the constants
in the type and body of each copy. This audit is outside the proof. -/
open Lean Elab Command

private def auditOne (modName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? modName | throwError "missing requested module {modName}"
  let data := env.header.moduleData[idx.toNat]!
  unless data.constNames.size == data.constants.size do
    throwError "incomplete declaration table in {modName}"
  let mut proofs := 0
  let mut added := 0
  let mut used := 0
  let mut direct := 0
  let mut unsafeCount := 0
  for n in data.constNames, c in data.constants do
    unless n == c.name do throwError "wrong declaration name in {modName}"
    if c.isTheorem then proofs := proofs + 1
    if c.isAxiom then
      added := added + 1
      IO.println s!"AXIOM\t{modName}\t{c.name}"
    if c.isUnsafe then unsafeCount := unsafeCount + 1
    let mut bad : NameSet := {}
    for dep in c.getUsedConstantsAsSet.insert c.name do
      unless (env.toKernelEnv.find? dep).isSome do
        throwError "unknown dependency {dep} of {modName}.{c.name}"
      for a in ← collectAxioms dep do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad.insert a
    for a in bad do
      IO.println s!"USES\t{modName}\t{c.name}\t{a}"
      used := used + 1
    direct := direct + 1
  IO.println s!"MODULE\t{modName}\t{direct}\t{proofs}\t{added}\t{used}\t{unsafeCount}"

elab "auditAll " mods:str : command => do
  let mut seen : NameSet := {}
  for s in mods.getString.splitOn " " do
    let name := s.toName
    if s.isEmpty || seen.contains name then throwError "empty or duplicate requested module"
    seen := seen.insert name
    auditOne name
  IO.println "END_CLOSURE"
