/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChronologicalSparseCm
public import RationalFromSolvedCm
public import ReachedRecoverStageCm

public section

/-! The chronological solver and the reached recovery share one
physical validated reply and return through the canonical Compact ports. -/
noncomputable section
namespace ChronologicalRecoveryCm

open BitTape

abbrev Sparse := ChronologicalSparseCm.Tape
abbrev Base := ChronologicalSparseCm.Base
abbrev Pub := ReachedRecoverStageCm.Pub
abbrev Itinerary := ReachedRecoverStageCm.Itinerary
abbrev Tape := ReachedRecoverStageCm.Tape ⊕ Option (Fin 3)

private def port (i : Base) : ReachedRecoverStageCm.Tape := .inr (.inl (.inl (.inl i)))

private def sparseLink : Link Sparse Tape where
  toSlot
    | .inl (.inl i) => some (.inl (port i))
    | .inl (.inr w) => some (.inr (some w))
    | .inr () => some (.inr none)
  fromSlot
    | .inl (.inr (.inl (.inl (.inl i)))) => some (.inl (.inl i))
    | .inr (some w) => some (.inl (.inr w))
    | .inr none => some (.inr ())
    | _ => none
  forward := by rintro ((_ | _) | _) j h <;> cases h <;> rfl
  backward := by rintro ((_ | (((_ | _) | _) | _)) | (_ | _)) i h <;> cases h <;> rfl

private def recoveryLink : Link ReachedRecoverStageCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def pub (s : Store Sparse Cell) (p : Store Pub Cell) : Store Pub Cell
  | .inl (.inl i) => s (.inl (.inl i))
  | i => p i

def recoveryInput (s : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (p : Store Pub Cell) (f : Store Itinerary Cell) :=
  ReachedRecoverStageCm.bank c (pub s p) f

@[expose] def store (s : Store Sparse Cell) (r : Store ReachedRecoverStageCm.Tape Cell) : Store Tape Cell
  | .inl i => r i
  | .inr (some w) => s (.inl (.inr w))
  | .inr none => s (.inr ())

def block :=
  (sparseLink.drawSub ChronologicalSparseCm.block).seq
    (recoveryLink.drawSub (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block))

theorem run {s t : Store Sparse Cell} {c : Store Compact.Stack Cell}
    {p : Store Pub Cell} {f : Store Itinerary Cell}
    {r : Store ReachedRecoverStageCm.Tape Cell} {coins : List Bool} {cost fee : ℕ}
    (solve : ChronologicalSparseCm.block.Exec s t coins cost)
    (recover : (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
      (recoveryInput t c p f) r [] fee) :
    block.Exec (store s (recoveryInput s c p f)) (store t r) coins (cost + 1 + fee) := by
  have one := sparseLink.drawRun solve
    (m := store s (recoveryInput s c p f)) (s := store t (recoveryInput t c p f))
    (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl)
    (by
      rintro ((_ | (((_ | _) | _) | _)) | (_ | _)) z <;> first | rfl | cases z)
  have final := recoveryLink.drawRun recover
    (m := store t (recoveryInput t c p f)) (s := store t r)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (_ | _)) h <;> first | rfl | cases h)
  simpa only [block, List.append_nil] using one.seq final

end ChronologicalRecoveryCm

#print axioms ChronologicalRecoveryCm.run
