import Lean.CoreM
import Lean.Util.FoldConsts

/-! An independent check of dependencies beyond the local modules.

Read every local declaration, including each copy of a repeated theorem.
Load only external libraries into the kernel environment. Walk the external
types and bodies directly, without the imported axiom summary extension.
This diagnostic makes no kernel additions and checks no proof in place of
the main replay.
-/
open Lean

private def dependencies (c : ConstantInfo) : NameSet := Id.run do
  let mut names := c.getUsedConstantsAsSet
  if let .recInfo recursor := c then
    for rule in recursor.rules do
      names := names.insert rule.ctor ++ rule.rhs.getUsedConstantsAsSet
  return names

private def external (env : Kernel.Environment) (roots : NameSet) :
    IO (Nat × Nat × NameSet) := do
  let mut todo := roots.toArray
  let mut visited : NameSet := {}
  let mut found : NameSet := {}
  let mut edges := 0
  while !todo.isEmpty do
    let key := todo.back!
    todo := todo.pop
    if visited.contains key then continue
    visited := visited.insert key
    let some c := env.find? key
      | throw <| IO.userError s!"missing external constant {key}"
    if c.name != key then throw <| IO.userError "wrong external name"
    if c.isAxiom then found := found.insert key
    for n in dependencies c do
      edges := edges + 1
      if !visited.contains n then todo := todo.push n
  return (visited.size, edges, found)

private def legal (names : NameSet) : Bool :=
  names.toArray.all fun n =>
    n == ``propext || n == ``Classical.choice || n == ``Quot.sound

def main (args : List String) : IO Unit := do
  let [path, badName] := args | throw <| IO.userError "expected plan and negative control name"
  initSearchPath (← findSysroot)
  let mut libraries : Array Import := #[]
  let mut files : Array (String × String) := #[]
  for row in ← IO.FS.lines path do
    match row.splitOn "\t" with
    | ["EXT", n] => libraries := libraries.push {module := n.toName}
    | ["LOCAL", n, p] => files := files.push (n,p)
    | _ => throw <| IO.userError "invalid plan row"
  if libraries.isEmpty || files.isEmpty then throw <| IO.userError "empty plan"
  let base ← importModules libraries {} (trustLevel := 0) (loadExts := false)
  let kernel := base.toKernelEnv
  let bad := badName.toName
  let (_, _, control) ← external kernel (.ofList [bad])
  unless control.contains bad && !legal control do
    throw <| IO.userError "failed to detect a prohibited dependency"
  IO.println s!"REJECTED\t{bad}"
  let mut seen : NameSet := {}
  let mut roots : NameSet := {}
  let mut total := 0
  let mut localEdges := 0
  for (name, file) in files do
    let (data, _) ← readModuleData file
    if data.isModule || data.constNames.size != data.constants.size then
      throw <| IO.userError s!"invalid declaration table {name}"
    let mut here : NameSet := {}
    let mut proofs := 0
    for n in data.constNames, c in data.constants do
      if c.name != n || here.contains n || c.isAxiom || c.isUnsafe then
        throw <| IO.userError s!"rejected local declaration {name}.{n}"
      if c.isTheorem then proofs := proofs + 1
      here := here.insert n
      seen := seen.insert n
      if (kernel.find? n).isSome then roots := roots.insert n
    for c in data.constants do
      for n in dependencies c do
        localEdges := localEdges + 1
        if !seen.contains n then roots := roots.insert n
    total := total + data.constants.size
    IO.println s!"LOCAL\t{name}\t{data.constants.size}\t{proofs}"
  let (vertices, edges, axioms) ← external kernel roots
  for n in axioms.toArray.qsort Name.lt do IO.println s!"ASSUMPTION\t{n}"
  unless legal axioms do throw <| IO.userError "nonstandard axiom in external dependency closure"
  IO.println s!"END\t{files.size}\t{total}\t{seen.size}\t{localEdges}\t{roots.size}\t{vertices}\t{edges}"
