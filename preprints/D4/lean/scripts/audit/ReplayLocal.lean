import Lean.CoreM
import Lean.Replay
import Lean.Compiler.Old

/-!
A stand-alone diagnostic, never imported by the proof.
Load external libraries only. Re-add each local module through Lean's own
kernel with trust level zero. A finite native decision is still an axiom
for this test. The driver checks its exact name against the census.
-/
open Lean

private def testKernel (base : Environment) : IO Unit := do
  -- This deliberately mistyped term must be refused at the kernel boundary.
  let wrong : TheoremVal := {
    name := `D4AuditControl.invalid
    type := mkConst ``False
    value := mkConst ``True.intro
    levelParams := [] }
  match base.toKernelEnv.addDeclCore 0 0 (.thmDecl wrong) (cancelTk? := none) with
  | .error (.declTypeMismatch ..) => IO.println "CONTROL\tdeclTypeMismatch"
  | .error _ => throw <| IO.userError "different error for kernel control"
  | .ok _ => throw <| IO.userError "kernel accepted invalid control"

private def addFile (base : Environment) (m : String) (file : System.FilePath) :
    IO Environment := do
  let (data, _) ← readModuleData file
  if data.isModule || data.constNames.size != data.constants.size then
    throw <| IO.userError s!"unsupported or incomplete module {m}"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut adds := 0
  let mut duplicates : Array TheoremVal := #[]
  for n in data.constNames, c in data.constants do
    if n != c.name || fresh.contains n then
      throw <| IO.userError s!"duplicate or mismatched name in {m}: {n}"
    if let some prev := base.toKernelEnv.find? n then
      -- Independent modules can generate the same equation theorem.
      -- Lean.Replay compares the signatures and skips the second value.
      -- Also check that second value under a disposable fresh name.
      match c, prev with
      | .thmInfo a, .thmInfo b =>
        unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
            a.all == b.all do throw <| IO.userError s!"inconsistent theorem {m}: {n}"
        duplicates := duplicates.push a
      | _, _ => throw <| IO.userError s!"duplicate non-theorem {m}: {n}"
    if c.isUnsafe then throw <| IO.userError s!"unsafe declaration in {m}: {n}"
    if c.isAxiom then
      adds := adds + 1
      IO.println s!"AXIOM\t{m}\t{n}"
    if c.isTheorem then thms := thms + 1
    fresh := fresh.insert n c
  let result ← base.replay fresh
  for t in duplicates do
    let tmp := Name.str (Name.str `D4AuditControl.duplicate m) t.name.toString
    let copy := {t with name := tmp, all := [tmp]}
    match result.toKernelEnv.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none) with
    | .error _ => throw <| IO.userError s!"kernel refused second proof {m}: {t.name}"
    | .ok _ => IO.println s!"REPEATED\t{m}\t{t.name}"
  -- Lean skips partial code when replaying logical declarations. Require
  -- that these are generated recursion companions of replayed definitions.
  -- Check their original mutual blocks separately and discard the extension.
  let mut aux := result.toKernelEnv
  for c in data.constants do
    if c.isPartial then
      let some original := Compiler.isUnsafeRecName? c.name
        | throw <| IO.userError s!"unrecognized partial declaration {c.name}"
      let some real := result.toKernelEnv.find? original
        | throw <| IO.userError s!"missing original {original}"
      if c.type != real.type || c.levelParams != real.levelParams ||
         (result.toKernelEnv.find? c.name).isSome then
        throw <| IO.userError s!"unexpected companion {c.name}"
      let .defnInfo info := c | throw <| IO.userError "not a definition"
      if info.all.head? == some c.name then
        let defs ← info.all.mapM fun n => do
          let some (ConstantInfo.defnInfo d) := fresh.get? n | throw <| IO.userError "unknown companion"
          unless d.safety == .partial && d.all == info.all do
            throw <| IO.userError "invalid companion group"
          return d
        match aux.addDeclCore 0 0 (.mutualDefnDecl defs) (cancelTk? := none) with
        | .error _ => throw <| IO.userError s!"kernel rejected companions {info.all}"
        | .ok next => aux := next
      IO.println s!"COMPANION\t{m}\t{c.name}"
  for c in data.constants do
    let some d := aux.find? c.name
      | throw <| IO.userError s!"replay missed {m}: {c.name}"
    if c.type != d.type || c.levelParams != d.levelParams ||
       c.isAxiom != d.isAxiom || c.isTheorem != d.isTheorem then
      throw <| IO.userError s!"changed declaration in {m}: {c.name}"
  let deps := String.intercalate "," (data.imports.toList.map fun i => i.module.toString)
  IO.println s!"REPLAY\t{m}\t{fresh.size}\t{thms}\t{adds}\t{deps}"
  return result

def main (args : List String) : IO Unit := do
  let [plan] := args | throw <| IO.userError "expected replay plan"
  initSearchPath (← findSysroot)
  let tokens ← IO.FS.lines plan
  let mut external : Array Import := #[]
  let mut modules : Array (String × String) := #[]
  for line in tokens do
    match line.splitOn "\t" with
    | ["EXT", name] => external := external.push {module := name.toName}
    | ["LOCAL", name, path] => modules := modules.push (name,path)
    | _ => throw <| IO.userError "bad plan line"
  if external.isEmpty || modules.isEmpty then throw <| IO.userError "empty selection"
  let mut env ← importModules external {} (trustLevel := 0)
  testKernel env
  for (m,file) in modules do
    env ← addFile env m file
  IO.println s!"END_REPLAY\t{modules.size}"
