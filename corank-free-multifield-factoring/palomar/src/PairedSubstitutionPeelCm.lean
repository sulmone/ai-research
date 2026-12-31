/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandSubstitutionCm
public import PrivateSeededPairedBandsCm
public import PrivateRowChronologyCm

public section

/-! Copy and orient the two live paired receipt tapes. The emitted
ordered substitution stream is reusable for other retained rows. -/
noncomputable section
namespace PairedSubstitutionPeelCm

open BitTape BitXCode BitTape.Packing
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open PairedBandSubstitutionCm (PairReceipt certificates rules Fits packer)
open PrivateSeededPairedBandsCm (firstKeyPort laterKeyPort)

set_option maxRecDepth 28000
set_option maxHeartbeats 2600000

abbrev Band := PrivateSeededPairedBandsCm.Port
abbrev Port := Band ⊕ (Walk.Port ⊕ (Walk.Port ⊕ Unit))

local instance : DecidableEq Port := Classical.decEq _

def bank (band : Store Band Cell) (compiler peel : Store Walk.Port Cell) (work : List Cell) : Store Port Cell
  | .inl i => band i
  | .inr (.inl i) => compiler i
  | .inr (.inr (.inl i)) => peel i
  | .inr (.inr (.inr ())) => work

@[expose] def compiled : Port := .inr (.inl .src)
private def peelSource : Port := .inr (.inr (.inl .src))
private def workPort : Port := .inr (.inr (.inr ()))

private def compilerLink : Link Walk.Port Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|(_|_))) i h <;> cases h; rfl

private def peelLink : Link Walk.Port Port where
  toSlot i := some (.inr (.inr (.inl i)))
  fromSlot | .inr (.inr (.inl i)) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|(_|_))) i h <;> cases h; rfl

private def flushLink : Link Bool Port where
  toSlot | false => some workPort | true => some compiled
  fromSlot | .inr (.inr (.inr ())) => some false | .inr (.inl .src) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(p|(_|u))) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases u
      cases h
      rfl

private def copyReceipt (p : Band) := Block.copy (I:=Port) (.inl p) workPort (by nofun)
private def flush := flushLink.subcall PrivateRowChronologyCm.flush
private def runCompiler := compilerLink.subcall PairedBandSubstitutionCm.block
private def copyRules := Block.copy compiled peelSource (by nofun)
private def peel := peelLink.subcall OrderedPhysicalPeelCm.block

def prepare := (((copyReceipt laterKeyPort).seq flush).seq ((copyReceipt firstKeyPort).seq flush)).seq runCompiler
def block := prepare.seq (copyRules.seq peel)

theorem certificates_append (first later : List PairReceipt) :
    certificates (first++later) = certificates first ++ certificates later := by
  simp [certificates, PrivateCompletionDictionaryCm.frames, batch, List.flatMap_append]

theorem actual_frames (tags : List PairedTargetReceiptCm.Tag) :
    ∃ xs : List PairReceipt, xs.map PairReceipt.tag = tags ∧
      certificates xs = PairedBandTargetQueueCm.frames tags := by
  have same : ∃ xs : List PairReceipt, xs.map PairReceipt.tag = tags := by
    induction tags with
    | nil => exact ⟨[], rfl⟩
    | cons t ts ih =>
      obtain ⟨x, hx⟩ := PairedBandSubstitutionCm.represented t
      obtain ⟨xs, hxs⟩ := ih
      exact ⟨x::xs, by simp only [List.map_cons, hx, hxs]⟩
  obtain ⟨xs, rfl⟩ := same
  exact ⟨xs, rfl, by
    simp [certificates, PairedBandTargetQueueCm.frames, PrivateCompletionDictionaryCm.records,
      List.map_map]
    rfl⟩

private theorem copied (band : Store Band Cell) (peel : Store Walk.Port Cell)
    (p : Band) (i : ℕ) (prior data : List Cell) (read : band p = data.reverse) :
    (copyReceipt p).Exec (bank band (Walk.place prior (num i) []) peel [])
      (bank band (Walk.place prior (num i) []) peel data.reverse) (3*data.length+4) := by
  have done := Block.copy_exec (.inl p : Port) workPort (by nofun)
    (m:=bank band (Walk.place prior (num i) []) peel [])
    (s:=bank band (Walk.place prior (num i) []) peel data.reverse)
    read rfl rfl (by
      rintro (_|(_|(_|u))) h
      · rfl
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim)
  simpa only [copyReceipt, List.length_reverse] using done

private theorem pushed (band : Store Band Cell) (peel : Store Walk.Port Cell)
    (i : ℕ) (prior data : List Cell) :
    flush.Exec (bank band (Walk.place prior (num i) []) peel data.reverse)
      (bank band (Walk.place (data++prior) (num i) []) peel []) (data.length+1) := by
  apply flushLink.subrun (PrivateRowChronologyCm.flush_exec data prior)
  · intro p; cases p <;> rfl
  · intro p; cases p <;> rfl
  · rintro (_|(p|(_|u))) h
    · rfl
    · cases p <;> first | rfl | cases h
    · rfl
    · cases u
      cases h

@[expose] def prepFee (M : ℕ) (first later : List PairReceipt) :=
  (3*(certificates later).length+4 + 1 + ((certificates later).length+1)) + 1 +
  (3*(certificates first).length+4 + 1 + ((certificates first).length+1)) + 1 +
  Walk.price packer.code (packer.fee M) (first++later).length

theorem prepared {M i : ℕ} (band : Store Band Cell) (row : Store Walk.Port Cell)
    (first later : List PairReceipt)
    (firstRead : band firstKeyPort = (certificates first).reverse)
    (laterRead : band laterKeyPort = (certificates later).reverse)
    (fits : Fits M i (first++later)) :
    let rs := rules i (first++later)
    prepare.Exec (bank band (Walk.place [] (num i) []) row [])
      (bank band (Walk.place (OrderedPhysicalPeelCm.frames atomTree rs)
        (num (i+2*(first++later).length)) []) row []) (prepFee M first later) := by
  intro rs
  let fs := certificates first
  let ls := certificates later
  have a := copied band row laterKeyPort i [] ls laterRead
  have b := pushed band row i [] ls
  have c := copied band row firstKeyPort i (ls++[]) fs firstRead
  have d := pushed band row i (ls++[]) fs
  have build := PairedBandSubstitutionCm.format (first++later) fits
  rw [certificates_append] at build
  have raw : fs ++ (ls ++ []) = certificates first ++ certificates later := by simp [fs,ls]
  rw [← raw] at build
  have finish := compilerLink.subrun build
    (m:=bank band (Walk.place (fs++(ls++[])) (num i) []) row [])
    (s:=bank band (Walk.place (OrderedPhysicalPeelCm.frames atomTree rs)
      (num (i+2*(first++later).length)) []) row [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|(_|_))) h <;> first | rfl | cases h)
  exact ((a.seq b).seq (c.seq d)).seq finish

@[expose] def fee (M limit i : ℕ) (first later : List PairReceipt) :=
  prepFee M first later + 1 + (3*(OrderedPhysicalPeelCm.frames atomTree (rules i (first++later))).length+4 + 1 +
    Walk.price OrderedPhysicalPeelCm.program limit (rules i (first++later)).length)

theorem mounted {M limit i : ℕ} (band : Store Band Cell) (row : Row StampedAtom)
    (first later : List PairReceipt)
    (firstRead : band firstKeyPort = (certificates first).reverse)
    (laterRead : band laterKeyPort = (certificates later).reverse)
    (fits : Fits M i (first++later))
    (peelFits : OrderedPhysicalPeelCm.Fits atomTree limit (rules i (first++later)) row) :
    let rs := rules i (first++later)
    block.Exec (bank band (Walk.place [] (num i) []) (Walk.place [] (row.tree atomTree) []) [])
      (bank band (Walk.place (OrderedPhysicalPeelCm.frames atomTree rs) (num (i+2*(first++later).length)) [])
        (Walk.place [] ((OrderedPhysicalPeelCm.peeled row rs).tree atomTree) []) [])
      (fee M limit i first later) := by
  intro rs
  let fs := OrderedPhysicalPeelCm.frames atomTree rs
  let ready := Walk.place fs (num (i+2*(first++later).length)) []
  let start := Walk.place [] (row.tree atomTree) []
  let loaded := Walk.place fs (row.tree atomTree) []
  let done := Walk.place [] ((OrderedPhysicalPeelCm.peeled row rs).tree atomTree) []
  have prep := prepared band start first later firstRead laterRead fits
  have move : copyRules.Exec (bank band ready start []) (bank band ready loaded []) (3*fs.length+4) :=
    Block.copy_exec compiled peelSource (by nofun) rfl rfl rfl (by
      rintro (_|(_|(p|u))) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases u
        rfl)
  have consumed := peelLink.subrun (OrderedPhysicalPeelCm.exec peelFits)
    (m:=bank band ready loaded []) (s:=bank band ready done [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|(_|_))) h <;> first | rfl | cases h)
  exact prep.seq (move.seq consumed)

end PairedSubstitutionPeelCm

#print axioms PairedSubstitutionPeelCm.mounted
