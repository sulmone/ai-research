/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedExpandedFieldCm
public import SignedFieldRowSelectCm

public section

/-! Read the same validated reply on the exact post-peel field atom
frames and produce their selected chronological stream. -/
noncomputable section
namespace SelectedExpandedSignedRowsCm

open BitTape BitTape.Packing
open SelectedExpandedFieldCm (SignedRow fieldAtoms selected)
open SelectedRationalRootsCm (chosen)
open ExpandedSignedSplitCm (signedAtomTree)

set_option maxHeartbeats 1000000
set_option maxRecDepth 29000

abbrev Tape := SelectedRationalRootsCm.Tape Unit

@[expose] def stream (rs : List ExpandedSignedSplitCm.SignedAtom) := batch signedAtomTree rs

@[expose] def view (rs : List SignedRow) (field : ℕ) :=
  rs.map (fun row => stream (fieldAtoms row field))

@[expose] def measured (w : ℕ) (rs : List SignedRow) (field : ℕ) (reply : Pick.Answer) :=
  SelectedRationalRootsCm.fee w (view rs field) reply 1

private def hold : Block Unit := Order.Control.one (fun _ _ => .stay)

def block := SelectedRationalRootsCm.block () hold

theorem serialized (rs : List SignedRow) (field : ℕ) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (view rs field) reply).flatten = stream (selected rs field reply) := by
  rw [view, SelectedRationalRootsCm.chosen_map, selected]
  induction chosen rs reply with
  | nil => rfl
  | cons row tail ih =>
    simp only [stream, List.map_cons, List.flatten_cons, List.flatMap_cons, batch, List.flatMap_append] at ih ⊢
    rw [ih]

theorem compiled_field (rs : List SignedRow) (field : ℕ) (r : SignedRow) (present : r ∈ rs) :
    stream (fieldAtoms r field) ∈ view rs field ∧
      SignedFieldRowSelectCm.output field r =
        BitXCode.T.pair r.identity (BitYPrivate.listTree signedAtomTree (fieldAtoms r field)) :=
  ⟨List.mem_map_of_mem present, rfl⟩

theorem exec (w : ℕ) (rs : List SignedRow) (field : ℕ) (reply : Pick.Answer) :
    let v := view rs field
    let data := stream (selected rs field reply)
    block.Exec (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w v reply) (fun _ => []))
      (SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output v reply))
        (fun _ => data)) (measured w rs field reply) := by
  intro v data
  have depart : hold.Exec (fun _ => data) (fun _ => data) 1 := Order.Control.exec _ _ _ (fun _ => rfl)
  exact SelectedRationalRootsCm.selected_exec () hold w v reply rfl (serialized rs field reply).symm
    (by rintro ⟨⟩ h; cases (h rfl)) depart

end SelectedExpandedSignedRowsCm

#print axioms SelectedExpandedSignedRowsCm.exec
