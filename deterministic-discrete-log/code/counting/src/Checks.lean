import Branches
import Recombine
import Lean.Util.CollectAxioms

namespace OneStepChecks
open OneStepIndex

-- Independent small expectations. The weights are 1 and 2, stored minus one.
private def prices : Fin 2 → ℕ := fun z => z.val
private def ranks := index 2 prices 4
private def decoded := (List.finRange (N 2 prices 4)).map fun k => List.ofFn (ranks k).val
private def encoded := (List.finRange (N 2 prices 4)).map fun k => (ranks.symm (ranks k)).val

#guard cachedCount 0 Fin.elim0 0 == 1
#guard cachedCount 2 prices 0 == 1
#guard cachedCount 20 (fun _ => 0) 20 == 137846528820
#guard decoded == [[0,0],[0,1],[0,2],[1,0],[1,1],[2,0],[2,1],[3,0],[4,0]]
#guard encoded == List.range 9
#eval decoded

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in #[`Modes, `PacketModes, `Branches, `Taper, `Points, `Guard, `Recombine] do
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    let mut count : Nat := 0
    for (n, c) in env.constants do
      if c.isTheorem && env.getModuleIdxFor? n == some idx then
        let axioms ← liftCoreM <| collectAxioms n
        unless axioms.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
          throwError "unexpected axioms for {n}: {axioms}"
        count := count + 1
    if count == 0 then throwError "empty theorem audit for {m}"
    logInfo m!"Checked axiom dependencies of {count} theorems in {m}."

end OneStepChecks
