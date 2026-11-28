import Lean.Replay

open Lean

-- Same per-module kernel operation as LeanChecker.replayFromImports.
-- Recreate the module-system import visibility used when compiling the input.
unsafe def main (args : List String) : IO Unit := do
  let [arg] := args | throw <| IO.userError "one module name is required"
  let name := arg.toName
  initSearchPath (← findSysroot)
  let o ← findOLean name
  let parts ← readModuleDataParts #[o, OLeanLevel.server.adjustFileName o,
                                    OLeanLevel.private.adjustFileName o]
  let #[(mod, _), _, (localData, _)] := parts | throw <| IO.userError "missing module part"
  unless mod.isModule do throw <| IO.userError "expected a module-system object"
  let env ← importModules mod.imports {} (trustLevel := 0) (level := .exported)
  let mut decls := {}
  for n in localData.constNames, ci in localData.constants do
    decls := decls.insert n ci
  discard <| env.toKernelEnv.replay decls
  IO.println s!"accepted module-visible replay {name} ({decls.size} constants in private part)"
  env.freeRegions
