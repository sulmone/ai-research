module

import Lean
import all Lean.Util.CollectAxioms

open Lean

namespace PalomarShapeAudit

private def owner (env : Environment) (decl : Name) : Option Name := do
  let index ← env.getModuleIdxFor? decl
  env.header.moduleNames[index.toNat]?

private abbrev Compare := StateT (Std.HashSet (Name × Name)) IO

private def requireShape (ok : Bool) (message : String) : Compare Unit := do
  unless ok do throw (IO.userError message)

private def requireConstant (env : Environment) (name : Name) : IO ConstantInfo := do
  let some info := env.checked.get.find? name
    | throw (IO.userError s!"Missing kernel declaration {name}")
  return info

mutual
  private partial def sameExpr (c s : Environment) (a b : Expr) : Compare Unit := do
    match a, b with
    | .mdata _ a, b => sameExpr c s a b
    | a, .mdata _ b => sameExpr c s a b
    | .const x us, .const y vs =>
      requireShape (us == vs) s!"Different universes at {x} and {y}"
      sameConstant c s x y
    | .app f a, .app g b =>
      sameExpr c s f g
      sameExpr c s a b
    | .lam _ atype a ai, .lam _ btype b bi
    | .forallE _ atype a ai, .forallE _ btype b bi =>
      requireShape (ai == bi) "Different binder kinds"
      sameExpr c s atype btype
      sameExpr c s a b
    | .letE _ atype av a _, .letE _ btype bv b _ =>
      sameExpr c s atype btype
      sameExpr c s av bv
      sameExpr c s a b
    | .proj x i a, .proj y j b =>
      requireShape (i == j) "Different projection indices"
      sameConstant c s x y
      sameExpr c s a b
    | _, _ => requireShape (a == b) "Different expression shapes"

  private partial def sameConstant (c s : Environment) (a b : Name) : Compare Unit := do
    let cOwner := owner c a
    let sOwner := owner s b
    -- A common imported constant comes from the same pinned object in this run.
    if cOwner != some `Challenge then
      requireShape (a == b && cOwner == sOwner && cOwner.isSome)
        s!"Different shared constant: {a} and {b}"
      return
    if (← get).contains (a, b) then return
    modify (·.insert (a, b))
    let av ← requireConstant c a
    let bv ← requireConstant s b
    let isAutoProof (n : Name) : Bool :=
      match n with
      | .str _ s => s.startsWith "_proof_"
      | _ => false
    let isAutoMatch (n : Name) : Bool :=
      match n with
      | .str _ s => s.startsWith "match_"
      | _ => false
    let bothDefn := match av, bv with | .defnInfo _, .defnInfo _ => true | _, _ => false
    -- Compiler-generated per-module deduplicated helpers (`_proof_*` theorems and `match_*`
    -- definitions) may receive different owner prefixes when single-file Challenge.lean is
    -- compared against multi-module Solution.lean; their types and values are still checked below.
    let sameName := a == b ||
      (isPrivateName a && isPrivateName b && privateToUserName a == privateToUserName b) ||
      (av.isTheorem && bv.isTheorem && isAutoProof a && isAutoProof b) ||
      (bothDefn && isAutoMatch a && isAutoMatch b)
    requireShape sameName s!"Different interface names: {a} and {b}"
    requireShape (av.levelParams == bv.levelParams && av.isUnsafe == bv.isUnsafe &&
      av.isPartial == bv.isPartial) s!"Different declaration attributes at {a}"
    sameExpr c s av.type bv.type
    match av, bv with
    | .defnInfo x, .defnInfo y => sameExpr c s x.value y.value
    | .thmInfo _, .thmInfo _ => pure ()
    | .inductInfo x, .inductInfo y =>
      requireShape (x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numNested == y.numNested && x.isRec == y.isRec &&
        x.isReflexive == y.isReflexive && x.all.length == y.all.length &&
        x.ctors.length == y.ctors.length) s!"Different inductive declaration at {a}"
      for (x, y) in x.all.zip y.all do sameConstant c s x y
      for (x, y) in x.ctors.zip y.ctors do sameConstant c s x y
    | .ctorInfo x, .ctorInfo y =>
      requireShape (x.cidx == y.cidx && x.numParams == y.numParams &&
        x.numFields == y.numFields) s!"Different constructor at {a}"
      sameConstant c s x.induct y.induct
    | .recInfo x, .recInfo y =>
      requireShape (x.numParams == y.numParams && x.numIndices == y.numIndices &&
        x.numMotives == y.numMotives && x.numMinors == y.numMinors &&
        x.k == y.k && x.all.length == y.all.length && x.rules.length == y.rules.length)
        s!"Different recursor at {a}"
      for (x, y) in x.all.zip y.all do sameConstant c s x y
      for (x, y) in x.rules.zip y.rules do
        requireShape (x.nfields == y.nfields) s!"Different reduction rule at {a}"
        sameConstant c s x.ctor y.ctor
        sameExpr c s x.rhs y.rhs
    | _, _ => throw (IO.userError s!"Unsupported or different declaration at {a}")
end

private unsafe def run (output : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let challenge ← importModules #[{ module := `Challenge }] {} (level := .private)
  let solution ← importModules #[{ module := `Solution }] {} (level := .private)
  let some challengeIdx := challenge.getModuleIdx? `Challenge
    | throw (IO.userError "Challenge module is missing")
  let some challengeData := challenge.header.moduleData[challengeIdx.toNat]?
    | throw (IO.userError "Challenge import metadata is missing")
  unless challengeData.imports.all
      (fun i => i.module.getRoot == `Mathlib || i.module == `Init) do
    throw (IO.userError "Challenge has a direct import outside Mathlib and the Lean prelude")
  if solution.header.moduleNames.contains `Challenge then
    throw (IO.userError "Solution imports the challenge placeholder")

  let target := `OneNorm.completeFactorisation
  let c ← requireConstant challenge target
  let s ← requireConstant solution target
  unless c.isTheorem && s.isTheorem && owner challenge target == some `Challenge &&
      owner solution target == some `Solution && c.levelParams == s.levelParams do
    throw (IO.userError "The independent modules must each own the target theorem")
  -- Start from the type, leaving the challenge theorem's placeholder value unused.
  (sameExpr challenge solution c.type s.type).run' {}
  let axioms := CollectAxioms.runM solution (CollectAxioms.collectAndGet (fun _ _ => none) target)
  unless axioms.all (fun n => n == `propext || n == `Quot.sound || n == `Classical.choice) do
    throw (IO.userError s!"Disallowed solution axioms: {axioms}")
  let report := Json.mkObj [
    ("challenge_module", toJson "Challenge"),
    ("solution_module", toJson "Solution"),
    ("theorem_name", toJson target.toString),
    ("shape_matches", toJson true),
    ("solution_axioms", toJson (axioms.map Name.toString))]
  IO.FS.writeFile output (report.pretty ++ "\n")
  return 0

end PalomarShapeAudit

public unsafe def main (args : List String) : IO UInt32 := do
  let [output] := args
    | throw (IO.userError "Expected one output JSON path")
  PalomarShapeAudit.run output
