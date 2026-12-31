/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSparseCm
public import ChronologicalRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all ChronologicalRecoveryCm

public section

/-! Route the validated expanded-matrix answer into the live rational
and field recovery stage, using the solver's actual answer and status. -/
noncomputable section
namespace ExpandedRecoveryCm

open BitTape
open private sparseLink recoveryLink from ChronologicalRecoveryCm

abbrev Sparse := ExpandedSparseCm.Tape
abbrev Tape := ChronologicalRecoveryCm.Tape
abbrev Pub := ChronologicalRecoveryCm.Pub
abbrev Itinerary := ChronologicalRecoveryCm.Itinerary

@[expose] def mounted (s : Store Sparse Cell) : Store ChronologicalSparseCm.Tape Cell
  | .inl i => s i
  | .inr () => []

@[expose] def recoveryInput (s : Store Sparse Cell) :=
  ChronologicalRecoveryCm.recoveryInput (mounted s)

@[expose] def store (s : Store Sparse Cell) :=
  ChronologicalRecoveryCm.store (mounted s)

private def sparse : Link Sparse Tape where
  toSlot i := sparseLink.toSlot (.inl i)
  fromSlot i := (sparseLink.fromSlot i).bind (fun j => match j with
    | .inl p => some p
    | .inr () => none)
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by
    rintro ((_ | (((_ | _) | _) | _)) | (_ | _)) i h <;> cases h <;> rfl

def block :=
  (sparse.drawSub ExpandedSparseCm.block).seq
    (recoveryLink.drawSub (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block))

theorem run {s t : Store Sparse Cell} {c : Store Compact.Stack Cell}
    {p : Store Pub Cell} {f : Store Itinerary Cell}
    {r : Store ReachedRecoverStageCm.Tape Cell} {coins : List Bool} {cost fee : ℕ}
    (solve : ExpandedSparseCm.block.Exec s t coins cost)
    (recover : (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
      (recoveryInput t c p f) r [] fee) :
    block.Exec (store s (recoveryInput s c p f)) (store t r) coins (cost + 1 + fee) := by
  have one := sparse.drawRun solve
    (m := store s (recoveryInput s c p f)) (s := store t (recoveryInput t c p f))
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro ((_ | (((_ | _) | _) | _)) | (_ | _)) z <;> first | rfl | cases z)
  have final := recoveryLink.drawRun recover
    (m := store t (recoveryInput t c p f)) (s := store t r)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (_ | _)) h <;> first | rfl | cases h)
  simpa only [block, List.append_nil] using one.seq final

end ExpandedRecoveryCm

#print axioms ExpandedRecoveryCm.run
