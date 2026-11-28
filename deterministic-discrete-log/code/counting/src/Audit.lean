import Packet
import Lean.Util.CollectAxioms

#print axioms DlpBridge.localW_eq_kernelValue
#print axioms DlpBridge.packed_matrix
#print axioms DlpBridge.packing_orientation
#print axioms DlpBridge.packet_expansion
#print axioms DlpBridge.deformation_eq_sum_children

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[`FrontierKernel, `FrontierModes, `FrontierSplitting, `Bridge, `Packet]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let mut names := #[]
    for (n, c) in env.constants do
      if c.isTheorem && env.getModuleIdxFor? n == some idx then
        names := names.push n
    if names.isEmpty then throwError "no theorems in {m}"
    for n in names.qsort Name.quickLt do
      let axioms ← liftCoreM <| collectAxioms n
      unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
        throwError "unexpected axioms for {n}: {axioms}"
      logInfo m!"{m}: {n} depends on axioms: {axioms}"
    logInfo m!"AUDITED {m}: {names.size} theorem declarations"
