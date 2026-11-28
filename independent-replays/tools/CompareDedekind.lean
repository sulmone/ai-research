import Lean

open Lean

-- Read the compiler's declaration records. Keeping only these three modules
-- in memory avoids loading two full copies of the Mathlib import environment.
private def declarations (name : Name) : IO (Array ConstantInfo) := do
  let path ← findOLean name
  let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
                                    OLeanLevel.private.adjustFileName path]
  let some (data, _) := parts.back? | throw <| IO.userError s!"missing declarations for {name}"
  return data.constants

private def lookup (constants : Array ConstantInfo) (name : Name) : IO ConstantInfo := do
  let #[info] := constants.filter (·.name == name) | throw <| IO.userError s!"missing or duplicate {name}"
  return info

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let reference ← declarations `DedekindZetaChallenge
  let solution := (← declarations `DedekindZetaSolution) ++
    (← declarations `DedekindZetaZeroFree.Arithmetic.RayClasses.Character)
  let coes := (reference.map (·.name)).filter
    (fun n => n.toString.contains "instCoeFun" && !n.toString.contains "_private")
  let #[coe] := coes | throw <| IO.userError s!"unexpected function coercions {coes}"
  let names := #[`DedekindZetaZeroFree.main, `DedekindZetaZeroFree.heckeCorollary,
    `DedekindZetaZeroFree.RayClassCharacter, `DedekindZetaZeroFree.RayClassCharacter.mk,
    `DedekindZetaZeroFree.RayClassCharacter.toFun, `DedekindZetaZeroFree.RayClassCharacter.map_mul',
    `DedekindZetaZeroFree.RayClassCharacter.map_top', `DedekindZetaZeroFree.RayClassCharacter.eq_zero_iff',
    `DedekindZetaZeroFree.RayClassCharacter.map_span', `DedekindZetaZeroFree.RayClassCharacter.IsPrincipal, coe]
  for name in names do
    let a ← lookup reference name
    let b ← lookup solution name
    unless a.type == b.type && a.levelParams == b.levelParams do
      throw <| IO.userError s!"different type or universe parameters for {name}"
    match a, b with
    | .thmInfo _, .thmInfo _ => IO.println s!"MATCH theorem type and universes {name}"
    | .inductInfo x, .inductInfo y =>
      unless x.numParams == y.numParams && x.numIndices == y.numIndices && x.ctors == y.ctors do
        throw <| IO.userError s!"different inductive header for {name}"
      IO.println s!"MATCH inductive type, universes and constructor list {name}"
    | .ctorInfo x, .ctorInfo y =>
      unless x.numParams == y.numParams && x.numFields == y.numFields && x.induct == y.induct do
        throw <| IO.userError s!"different constructor for {name}"
      IO.println s!"MATCH constructor type, universes and arity {name}"
    | .defnInfo x, .defnInfo y =>
      unless x.value == y.value do throw <| IO.userError s!"different definition for {name}"
      IO.println s!"MATCH definition type, universes and body {name}"
    | _, _ => throw <| IO.userError s!"unexpected declaration kinds for {name}"
