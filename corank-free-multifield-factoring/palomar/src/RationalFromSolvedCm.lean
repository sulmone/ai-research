/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedRationalPortCm
public import Batteries.Tactic.OpenPrivate
import all ReachedRationalPortCm
public import SolverSignedJoinCm
import all SolverSignedJoinCm

public section

/-! Continue from the original matrix reply after an independently
mounted solver. The reply remains in its shared physical slot. -/
noncomputable section
namespace RationalFromSolvedCm

open BitTape BitXCode
open MainInternalChildLoop (Outcome)

abbrev Base := ArchivePrefixSolveCm.Tape

private def noOp : Draw.Block Base :=
  (Order.Control.one (fun (_ : View Base Cell) _ => .stay)).draw

def block := ReachedRationalPortCm.join noOp

variable {N : ℕ}

theorem ofReply (m : Store Base Cell)
    {before after : Store SolverSignedJoinCm.SignedTape Cell} {work : ℕ}
    (pass : (m SolverItineraryJoinCm.sparseStatus).head? = some (.bit true))
    (same : before (.inl (some .answer)) = m SolverItineraryJoinCm.sparseAnswer)
    (evaluated : ReachedSignedEvaluatorCm.block.Exec before after work)
    (positive : 0 < N) (out : Outcome N (ZMod N)) (tick : ℕ)
    (tree : ∀ i, after (.inr (.inl i)) = TreeIO.state (ReachedRationalPortCm.report out tick) true i) :
    ∃ ticks, block.Exec
      (ReachedRationalPortCm.staged (SolverSignedJoinCm.bank m (SelectedItineraryRootsCm.blankReply before))
        (Compact.bin N))
      (ReachedRationalPortCm.published (SolverSignedJoinCm.bank m after) (ReachedRationalPortCm.output out tick))
      [] ticks := by
  have skip : noOp.Exec m m [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have evaluated := SolverSignedJoinCm.reached skip pass same evaluated
  exact ⟨_, ReachedRationalPortCm.joined_exec evaluated pass positive out tick tree⟩

open private sparseLink branch idle accepted from SolverSignedJoinCm
open private signedLink select wait passed from ReachedRationalPortCm

theorem rejected (m : Store Base Cell) (before : Store SolverSignedJoinCm.SignedTape Cell)
    (bound : List Cell)
    (fail : (m SolverItineraryJoinCm.sparseStatus).head? ≠ some (.bit true)) :
    let start := ReachedRationalPortCm.staged (SolverSignedJoinCm.bank m before) bound
    ∃ work, block.Exec start start [] work := by
  intro start
  let inner := SolverSignedJoinCm.bank m before
  have stay : noOp.Exec m m [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have sparse := sparseLink.drawRun stay (m := inner) (s := inner)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have reject : accepted (peek inner) = false := by
    change ((m SolverItineraryJoinCm.sparseStatus).head? == some (.bit true)) = false
    exact beq_eq_false_iff_ne.mpr fail
  have skip : idle.Exec inner inner [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have stopped : branch.Exec inner inner [] (1 + 2) := by
    unfold branch
    exact Draw.Block.choose_no (cond := accepted) reject skip
  have one : (SolverSignedJoinCm.block noOp).Exec inner inner [] (1 + 1 + (1 + 2)) :=
    sparse.seq stopped
  have done := signedLink.drawRun one (m := start) (s := start)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  have noPublish : passed (peek start) = false := by
    change ((m SolverItineraryJoinCm.sparseStatus).head? == some (.bit true)) = false
    exact beq_eq_false_iff_ne.mpr fail
  have remain : wait.Exec start start [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have bypass : select.Exec start start [] (1 + 2) := by
    unfold select
    exact Draw.Block.choose_no (cond := passed) noPublish remain
  exact ⟨_, done.seq bypass⟩

end RationalFromSolvedCm

#print axioms RationalFromSolvedCm.ofReply
#print axioms RationalFromSolvedCm.rejected
