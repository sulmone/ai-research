import Lean

open Lean

/-- Read only the declarations compiled into the two selected modules. -/
def main (args : List String) : IO Unit := do
  let [comparisonModule] := args | throw <| IO.userError "Supply one comparison module"
  initSearchPath (← findSysroot)
  let (challenge, _) ← readModuleData (← findOLean `Challenge)
  let (target, _) ← readModuleData (← findOLean comparisonModule.toName)
  let get (e : ModuleData) (n : Name) := match e.constants.find? (·.name == n) with
    | some decl => pure decl
    | none => throw <| IO.userError s!"Missing declaration {n}"
  let s := `ArtinPrimitiveRootsConjecture.S
  let t := `ArtinPrimitiveRootsConjecture.artin_primitive_roots_infinite
  let .defnInfo a ← get challenge s | throw <| IO.userError "Challenge S kind"
  let .defnInfo b ← get target s | throw <| IO.userError "Target S kind"
  unless a.type == b.type && a.value == b.value && a.levelParams == b.levelParams do
    throw <| IO.userError "S expression mismatch"
  IO.println "MATCH S type, value and universe parameters"
  let .thmInfo x ← get challenge t | throw <| IO.userError "Challenge theorem kind"
  let .thmInfo y ← get target t | throw <| IO.userError "Target theorem kind"
  unless x.type == y.type && x.levelParams == y.levelParams do
    throw <| IO.userError "Theorem expression mismatch"
  IO.println s!"MATCH theorem type, kind and universe parameters in {comparisonModule}"
