module

import Lean
import all Lean.Util.CollectAxioms

open Lean

private def sortedNames (names : NameSet) : Array String :=
  (names.toArray.qsort Name.lt).map Name.toString

private def permits (allowed : NameSet) (axioms : Array Name) : Bool :=
  axioms.all allowed.contains

private def defEq (env : Environment) (lhs rhs : Expr) : IO Bool := do
  let (ok, _, _) ← (Meta.withTransparency .all (Meta.isDefEq lhs rhs)).toIO
    { fileName := "<release-audit>", fileMap := default,
      options := maxHeartbeats.set {} 0 }
    { env := env }
  return ok

private structure ModuleOrigin where
  name : Name
  toolchain : Bool
  dependency : Bool
  deriving Inhabited

private def moduleOrigin (leanLib packageLib : String) (name : Name) : IO ModuleOrigin := do
  let object ← IO.FS.realPath (← findOLean name)
  let path := object.toString
  let toolchain := (name.getRoot == `Init || name.getRoot == `Lean) &&
    path.startsWith leanLib
  return { name, toolchain, dependency := path.startsWith leanLib || path.startsWith packageLib }

private structure Inventory where
  constants : Nat := 0
  privateNames : Nat := 0
  axiomNames : NameSet := {}
  rejectedAxioms : Array (Name × Option Name) := #[]
  theorems : Array Name := #[]
  unresolved : Array Name := #[]

private def inventory (env : Environment) (origins : Array ModuleOrigin)
    (allowed : NameSet) : Inventory :=
  env.checked.get.constants.fold (fun acc decl info =>
    let acc := { acc with
      constants := acc.constants + 1
      privateNames := acc.privateNames + (if isPrivateName decl then 1 else 0) }
    let origin := (env.getModuleIdxFor? decl).bind fun index => origins[index.toNat]?
    match info with
    | .axiomInfo _ =>
      let acc := { acc with axiomNames := acc.axiomNames.insert decl }
      if allowed.contains decl || origin.any (·.toolchain) then acc
      else { acc with rejectedAxioms := acc.rejectedAxioms.push (decl, origin.map (·.name)) }
    | .thmInfo _ =>
      match origin with
      | none => { acc with unresolved := acc.unresolved.push decl }
      | some moduleOrigin =>
        if moduleOrigin.toolchain || moduleOrigin.dependency then acc
        else { acc with theorems := acc.theorems.push decl }
    | _ => acc) {}

private def proofAudit (env : Environment) (target : Name) (theorems : Array Name)
    (allowed : NameSet) : Array Name × Array (Name × Array Name) :=
  -- Share the traversal cache across all project roots and bypass imported summaries.
  CollectAxioms.runM env do
    let axiomsFor := CollectAxioms.collectAndGet (fun _ _ => none)
    let targetAxioms ← axiomsFor target
    let rejected ← theorems.foldlM (init := #[]) fun rejected thm => do
      let axioms ← axiomsFor thm
      return if permits allowed axioms then rejected else rejected.push (thm, axioms)
    return (targetAxioms, rejected)

public unsafe def main (args : List String) : IO UInt32 := do
  let [mode, moduleName, declaration, output] := args
    | throw (IO.userError "Expected STAGE|CANDIDATE|FIXTURE MODULE DECLARATION OUTPUT")
  unless mode == "STAGE" || mode == "CANDIDATE" || mode == "FIXTURE" do
    throw (IO.userError "Invalid audit mode")
  let sysroot ← findSysroot
  initSearchPath sysroot
  let leanLib := (← IO.FS.realPath (sysroot / "lib" / "lean")).toString ++ "/"
  let mod := moduleName.toName
  let root := declaration.toName
  let env ← importModules #[{ module := mod }] {} (level := .private)
  let modules := env.header.moduleNames
  IO.eprintln s!"Loaded {modules.size} modules at private import level"
  let some info := env.checked.get.find? root
    | throw (IO.userError s!"Missing declaration {root}")
  let isTheorem := info matches .thmInfo _
  let belongsToModule := (env.getModuleIdx? mod).isSome &&
    env.getModuleIdxFor? root == env.getModuleIdx? mod
  let expected := mkConst `UnconditionalChallenge.CoppersmithGoal
  let shape := mkConst `ChallengeShapeAudit.CoppersmithGoal
  let shapeOk ← defEq env expected shape
  let requiredType := if mode == "CANDIDATE" then expected else
    .forallE `cond
      (.forallE `rh (mkConst `RiemannHypothesis)
        (.forallE `grh (mkConst `PaperTheorem.PrimitiveDirichletGRH) shape .default) .default)
      shape .default
  let typeOk ← defEq env info.type requiredType
  let allowed : NameSet := (({} : NameSet).insert `propext).insert
    `Classical.choice |>.insert `Quot.sound
  let some packages ← IO.getEnv "WAVE3G_QB_PACKAGES"
    | throw (IO.userError "Missing verified package directory")
  let packageLib := (← IO.FS.realPath packages).toString ++ "/"
  let origins ← modules.mapM (moduleOrigin leanLib packageLib)
  let scan := inventory env origins allowed
  IO.eprintln s!"Checking {scan.constants} declarations and {scan.theorems.size} project theorem roots"
  let (rootAxioms, rejectedTheorems) := proofAudit env root scan.theorems allowed
  let rootOk := permits allowed rootAxioms
  let axiomsOk := scan.rejectedAxioms.isEmpty
  let thmsOk := rejectedTheorems.isEmpty && scan.unresolved.isEmpty
  let retired := (modules.filter (fun n => n.getRoot == `ArcsBound)).map Name.toString
  let apache := modules.contains `ArcsBoundApache
  let arcsOk := retired.isEmpty && apache
  let json := Json.mkObj [
    ("mode", toJson mode), ("solution_module", toJson moduleName),
    ("challenge_module", toJson "UnconditionalChallenge"),
    ("theorem_names", toJson #[declaration]), ("permitted_axioms", toJson (sortedNames allowed)),
    ("challenge_definitionally_equal", toJson shapeOk), ("target_type_matches", toJson typeOk),
    ("target_is_theorem", toJson isTheorem), ("target_owned_by_module", toJson belongsToModule),
    ("target_axioms", toJson (rootAxioms.map Name.toString)), ("target_axioms_passed", toJson rootOk),
    ("imported_modules", toJson modules.size), ("retired_arcs_modules", toJson retired),
    ("apache_arcs_imported", toJson apache), ("apache_arcs_only", toJson arcsOk),
    ("environment_constants", toJson scan.constants), ("environment_private_names", toJson scan.privateNames),
    ("environment_axioms", toJson (sortedNames scan.axiomNames)),
    ("no_non_toolchain_axioms_declared", toJson axiomsOk),
    ("rejected_axiom_origins", toJson (scan.rejectedAxioms.map fun (n, m) =>
      Json.mkObj [("declaration", toJson n.toString), ("module", toJson (m.map Name.toString))])),
    ("project_theorem_count", toJson scan.theorems.size),
    ("project_theorems_three_axioms_only", toJson thmsOk),
    ("project_theorem_violations", toJson (rejectedTheorems.map fun (thm, axioms) =>
      Json.mkObj [("declaration", toJson thm.toString), ("axioms", toJson (axioms.map Name.toString))])),
    ("unresolved_theorem_origins", toJson (scan.unresolved.map Name.toString))]
  IO.FS.writeFile output (json.pretty ++ "\n")
  if !shapeOk || !typeOk || !rootOk || !isTheorem || !belongsToModule || !arcsOk then
    return 1
  if !axiomsOk || !thmsOk then return 4
  return 0
