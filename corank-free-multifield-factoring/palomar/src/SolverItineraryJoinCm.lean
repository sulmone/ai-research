module

public import ArchivePrefixSolveCm
public import SelectedItineraryRootsCm

public section

/-! Pass the actual validated sparse answer cell to the selected-row
itinerary. A rejected sparse status skips the reconstruction. -/
noncomputable section
namespace SolverItineraryJoinCm

open BitTape

set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

abbrev Tape := ArchivePrefixSolveCm.Tape ⊕ SelectedItineraryRootsCm.Tape

@[expose] def sparseAnswer : ArchivePrefixSolveCm.Tape := .inl (.inr (.inl (.inr .ans)))
@[expose] def sparseStatus : ArchivePrefixSolveCm.Tape := .inl (.inr (.inl (.inr .status)))
@[expose] def resident : SelectedItineraryRootsCm.Tape := .inr (.inl (.inr true))

private def sparseLink : Link ArchivePrefixSolveCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def reconLink : Link SelectedItineraryRootsCm.Tape Tape where
  toSlot i := if i = resident then some (.inl sparseAnswer) else some (.inr i)
  fromSlot
    | .inl i => if i = sparseAnswer then some resident else none
    | .inr i => if i = resident then none else some i
  forward := by
    intro i port h
    by_cases same : i = resident <;> simp [same] at h ⊢ <;> subst port <;> simp [same]
  backward := by
    rintro (i | i) port h
    · by_cases same : i = sparseAnswer
      · subst i
        simp at h
        subst port
        simp
      · simp [same] at h
    · by_cases same : i = resident
      · simp [same] at h
      · simp [same] at h
        subst port
        simp [same]

@[expose] def bank (s : Store ArchivePrefixSolveCm.Tape Cell) (r : Store SelectedItineraryRootsCm.Tape Cell) :
    Store Tape Cell
  | .inl i => s i
  | .inr i => if i = resident then [] else r i

@[expose] def final (s : Store ArchivePrefixSolveCm.Tape Cell) (r : Store SelectedItineraryRootsCm.Tape Cell) :
    Store Tape Cell
  | .inl i => if i = sparseAnswer then r resident else s i
  | .inr i => if i = resident then [] else r i

@[expose] def passed (v : View Tape Cell) := decide (v (.inl sparseStatus) = some (.bit true))

private def stop := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
private def finish := Draw.Block.choose passed (reconLink.subcall SelectedItineraryRootsCm.fromResident).draw stop

def block := (sparseLink.drawSub ArchivePrefixSolveCm.block).seq finish

theorem rejected {start stopped : Store ArchivePrefixSolveCm.Tape Cell}
    (r : Store SelectedItineraryRootsCm.Tape Cell) {coins : List Bool} {work : ℕ}
    (solved : ArchivePrefixSolveCm.block.Exec start stopped coins work)
    (failed : (stopped sparseStatus).head? ≠ some (.bit true)) :
    block.Exec (bank start r) (bank stopped r) coins (work + 1 + (1 + 2)) := by
  have solve := sparseLink.drawRun solved (m := bank start r) (s := bank stopped r)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have nothing : stop.Exec (bank stopped r) (bank stopped r) [] 1 :=
    (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have rejected : passed (peek (bank stopped r)) = false := decide_eq_false failed
  have ended := Draw.Block.choose_no (P := (reconLink.subcall SelectedItineraryRootsCm.fromResident).draw)
    (cond := passed) rejected nothing
  simpa only [block, finish, List.append_nil] using solve.seq ended

theorem reached {start staged : Store ArchivePrefixSolveCm.Tape Cell}
    {before out : Store SelectedItineraryRootsCm.Tape Cell} {coins : List Bool} {work recWork : ℕ}
    (solved : ArchivePrefixSolveCm.block.Exec start staged coins work)
    (accepted : (staged sparseStatus).head? = some (.bit true))
    (shared : before resident = staged sparseAnswer)
    (reconstruction : SelectedItineraryRootsCm.fromResident.Exec before out recWork) :
    block.Exec (bank start before) (final staged out) coins (work + 1 + (recWork + 2)) := by
  have solve := sparseLink.drawRun solved (m := bank start before) (s := bank staged before)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have mount := reconLink.subrun reconstruction (m := bank staged before) (s := final staged out)
    (by
      intro i
      by_cases same : i = resident
      · subst i
        exact shared
      · simp [Link.get, reconLink, bank, same])
    (by
      intro i
      by_cases same : i = resident
      · subst i
        simp [Link.get, reconLink, final]
      · simp [Link.get, reconLink, final, same])
    (by
      rintro (i | i) unbound
      · have different : i ≠ sparseAnswer := by
          intro same
          subst i
          cases unbound
        simp [bank, final, different]
      · by_cases same : i = resident
        · simp [bank, final, same]
        · simp [reconLink, same] at unbound)
  have good : passed (peek (bank staged before)) = true := decide_eq_true accepted
  have ended := Draw.Block.choose_yes (D := stop) (cond := passed) good mount.draw
  simpa only [block, finish, List.append_nil] using solve.seq ended

end SolverItineraryJoinCm

#print axioms SolverItineraryJoinCm.rejected
#print axioms SolverItineraryJoinCm.reached
