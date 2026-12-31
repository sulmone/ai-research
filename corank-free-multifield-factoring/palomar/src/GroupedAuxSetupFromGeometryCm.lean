/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SetupFromGeometryCm
public import GroupedAuxProbeMountCm

public section

/-! Mount the grouped sampler after the exact numeric setup. The group
size stays on its own tape while the common setup installs the count. -/
noncomputable section
namespace GroupedAuxSetupFromGeometryCm

open BitTape BitXCode
open FreshSetupEntryCm (bank blank)
open FreshSetupBootCm (configured)
open SetupFromGeometryCm (packet readyBank)
open BitYBaseCalls (Coefficients initBody)

set_option maxRecDepth 31000
set_option maxHeartbeats 4700000

abbrev Setup := FreshSetupEntryCm.Tape
abbrev Scratch := FreshAuxPoolCm.Slot ⊕ Unit
abbrev Tape := Setup ⊕ Scratch

@[expose] def store (s : Store Setup Cell) (scratch : Store Scratch Cell) : Store Tape Cell := Sum.elim s scratch

private def boot : Link Setup Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

@[expose] def auxPort : GroupedAuxProbeMountCm.Tape → Tape
  | .inl (.inl i) => .inl (.inl (.inr i))
  | .inl (.inr i) => .inr (.inl i)
  | .inr () => .inr (.inr ())

private def aux : Link GroupedAuxProbeMountCm.Tape Tape where
  toSlot i := some (auxPort i)
  fromSlot
    | .inl (.inl (.inr i)) => some (.inl (.inl i))
    | .inr (.inl i) => some (.inl (.inr i))
    | .inr (.inr ()) => some (.inr ())
    | _ => none
  forward := by rintro ((_ | _) | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | _) | _) | (_ | _)) i h <;> cases h <;> rfl

@[expose] def groupScratch (size : ℕ) : Store Scratch Cell :=
  Sum.elim (fun _ => []) (fun _ => Arena.tally size)

def block := (boot.subcall SetupFromGeometryCm.block).draw.seq
  (aux.drawSub GroupedAuxProbeMountCm.block)

@[expose] def initial (N index cutoff n h groups size A fuel : ℕ) : Store Tape Cell :=
  store (bank (configured N index cutoff (packet N n h groups))
    (blank (ProbeBookEntryCm.inputPrefix N n A) fuel) [] []) (groupScratch size)

theorem reached (N index cutoff n h groups size A fuel : ℕ) (w : Stream)
    (openFields : ∀ built, Coefficients N n built → ∃ s bits price,
      GroupedAuxProbeMountCm.block.Exec
        (GroupedAuxProbeMountCm.start (readyBank N n h groups A fuel built) size) s bits price ∧
      Draw.Covers w 0 bits) :
    ∃ (final : Store Tape Cell) (s : Store GroupedAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ), block.Exec (initial N index cutoff n h groups size A fuel) final bits work ∧
      Draw.Covers w 0 bits ∧ ∀ i, final (auxPort i) = s i := by
  obtain ⟨built, bootWork, verified, formed⟩ := SetupFromGeometryCm.exec N index cutoff n h groups A fuel
  obtain ⟨s, bits, auxWork, drew, fair⟩ := openFields built verified
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let data := FreshSetupPacketCm.payload N n h groups u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := configured N index cutoff data false
  let mid := TreeIO.tape (.pair header seed)
  let count := Compact.bin groups
  let armed := store (bank publicState (readyBank N n h groups A fuel built) mid count) (groupScratch size)
  let final := store (bank publicState (fun i => s (.inl (.inl i))) mid count) (Sum.elim (fun i => s (.inl (.inr i))) (fun i => s (.inr i)))
  have prep := boot.subrun formed (m := initial N index cutoff n h groups size A fuel) (s := armed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have live := aux.drawRun drew (m := armed) (s := final)
    (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl) (by
      rintro (((_ | _) | i) | (_ | _)) h <;> first | rfl | (cases i <;> rfl) | cases h)
  exact ⟨final, s, bits, bootWork+1+auxWork,
    by simpa only [block, List.nil_append] using prep.draw.seq live,
    fair, by rintro ((_ | _) | _) <;> rfl⟩

end GroupedAuxSetupFromGeometryCm

#print axioms GroupedAuxSetupFromGeometryCm.reached
