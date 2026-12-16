import Lean.CoreM
import Lean.Replay

/-! A separate check on the two exported theorem types. This diagnostic
reads the types, without importing any of the proof's custom elaborators.
The proof terms themselves must be checked by the full kernel replay. -/
open Lean

private def restore (env : Environment) (data : ModuleData) : IO Environment := do
  let mut entries : Std.HashMap Name ConstantInfo := {}
  unless data.constNames.size == data.constants.size && !data.isModule do
    throw <| IO.userError "unsupported statement module"
  for name in data.constNames, item in data.constants do
    if entries.contains name || name != item.name || item.isAxiom || item.isUnsafe then
      throw <| IO.userError s!"unexpected statement declaration {name}"
    entries := entries.insert name item
  env.replay entries

private def theoremType (data : ModuleData) (n : Name) : IO Expr := do
  let #[.thmInfo thm] := data.constants.filter (fun c => c.name == n)
    | throw <| IO.userError s!"expected a single theorem named {n}"
  unless thm.levelParams.isEmpty do throw <| IO.userError s!"unexpected universe parameters on {n}"
  return thm.type

private def compareProp (env : Environment) (a b : Expr) (wanted : Bool) : IO Unit := do
  for e in [a,b] do
    unless !e.hasFVar && !e.hasMVar && !e.hasLooseBVars do
      throw <| IO.userError "open expression"
    let .ok sort := Kernel.check env {} e | throw <| IO.userError "not well typed"
    unless Kernel.isDefEqGuarded env {} sort (mkSort .zero) do
      throw <| IO.userError "comparison must be at Prop"
  let .ok value := Kernel.isDefEq env {} a b | throw <| IO.userError "comparison failed"
  unless value == wanted do throw <| IO.userError "unexpected result of type comparison"

/-- Compare two closed constants of the same type, for statements that are not
propositions such as `cubicCount`. -/
private def compareDef (env : Environment) (a b : Name) (wanted : Bool) : IO Unit := do
  let (x, y) := (mkConst a, mkConst b)
  let .ok tx := Kernel.check env {} x | throw <| IO.userError s!"not well typed {a}"
  let .ok ty := Kernel.check env {} y | throw <| IO.userError s!"not well typed {b}"
  let .ok same := Kernel.isDefEq env {} tx ty | throw <| IO.userError "type comparison failed"
  unless same do throw <| IO.userError s!"different types of {a} and {b}"
  let .ok value := Kernel.isDefEq env {} x y | throw <| IO.userError "comparison failed"
  unless value == wanted do throw <| IO.userError s!"unexpected result comparing {a} and {b}"

def main (args : List String) : IO Unit := do
  let [refFile, statementFile, proofFile, endFile, paperFile] := args
    | throw <| IO.userError "expected five objects"
  initSearchPath (← findSysroot)
  let (spec, _) ← readModuleData refFile
  let (stmt, _) ← readModuleData statementFile
  let (proof, _) ← readModuleData proofFile
  let (final, _) ← readModuleData endFile
  let (paper, _) ← readModuleData paperFile
  let expected := #[`Init, `Init, `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls,
    `Mathlib.MeasureTheory.Measure.Real, `Mathlib.Data.Set.Card,
    `Mathlib.Topology.Order.LiminfLimsup]
  unless spec.imports.map (·.module) == expected && stmt.imports.map (·.module) == expected &&
      proof.imports.map (·.module) == #[`Init, `Init, `PackingTheorem4, `SharpOptimality] &&
      final.imports.map (·.module) == expected &&
      paper.imports.map (·.module) == #[`Init, `Init, `EndStatement] do
    throw <| IO.userError "wrong declaration imports"
  let base ← importModules (expected.extract 1 expected.size |>.map (fun n => {module := n}))
    {} (trustLevel := 0)
  let env ← restore (← restore base spec) stmt
  let full ← theoremType proof `SpherePacking4.sphere_packing
  let upper ← theoremType proof `SpherePacking4.upper_bound
  unless full.isConstOf `SpherePacking4.Statement do throw <| IO.userError "wrong statement"
  compareProp env full (mkConst `D4Reference.full) true
  compareProp env upper (mkConst `D4Reference.required) true
  for n in [`D4Reference.weakCap, `D4Reference.wrongGap, `D4Reference.fixedWindow] do
    compareProp env upper (mkConst n) false
  compareProp env full upper false
  compareProp env full (mkForall `h .default (mkConst ``True) full) false
  IO.println "TYPES\tSpherePacking4.sphere_packing\tSpherePacking4.upper_bound\t2\t5"
  -- The paper's statements, against definitions written independently in
  -- Specification.lean. Regular24Cell and Proposition_2_1 are not compared:
  -- their natural formulation is equivalent but not definitionally equal.
  let papers ← restore (← restore env final) paper
  for (a, b, wrong) in [(`PaperStatements.cubicCount, `D4Reference.cubic, `D4Reference.cubicWide),
      (`PaperStatements.Theorem_1_1_a, `D4Reference.finiteVolume, `D4Reference.finiteVolumeNine),
      (`PaperStatements.OneHole, `D4Reference.oneHole, `D4Reference.oneHolePeriodic),
      (`PaperStatements.OpenBalls, `D4Reference.openBalls, `D4Reference.openBallsZero)] do
    compareDef papers a b true
    compareDef papers a wrong false
  IO.println "PAPER\tPaperStatements.cubicCount\tPaperStatements.Theorem_1_1_a\tPaperStatements.OneHole\tPaperStatements.OpenBalls\t4\t4"
