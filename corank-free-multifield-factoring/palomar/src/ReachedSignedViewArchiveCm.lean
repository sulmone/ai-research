/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedSignedViewRowCm
public import SelectedExpandedSignedRowsCm

public section

/-! Preserve the sealed post-peel archive and compile one physical
picker row for every ordinal of the retained ledger at this field. -/
noncomputable section
namespace ReachedSignedViewArchiveCm

open BitTape BitXCode BitTape.Packing
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedRadixRecoveryCm (injection)

set_option maxHeartbeats 1700000
set_option maxRecDepth 29000

abbrev Local := ReachedSignedViewRowCm.Tape
abbrev Tape := Local ⊕ Bool

@[expose] def bank (s : Store Local Cell) (sealed buffer : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr false => sealed
  | .inr true => buffer

@[expose] def dataAt : Tape := .inr true
@[expose] def archiveAt : Tape := .inr false
@[expose] def fieldAt : Tape := .inl (.inr .field)
private def unreadAt : Tape := .inl (.inr .unread)
private def reverseAt : Tape := .inl (.inr .views)

private def rowLink : Link Local Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (i|i) j h; cases h; rfl; cases h

private def copy := Block.copy archiveAt dataAt (by decide)
private def unpackPort : Bool → Tape | false => dataAt | true => unreadAt
private def unpackLink := injection unpackPort (by intro i j h; cases i <;> cases j <;> first | rfl | cases h)
private def orientPort : Bool → Tape | false => reverseAt | true => dataAt
private def orientLink := injection orientPort (by intro i j h; cases i <;> cases j <;> first | rfl | cases h)

def openArchive := copy.seq (unpackLink.subcall PrivateRowChronologyCm.flush)
private def lap := rowLink.subcall ReachedSignedViewRowCm.block
def walk := lap.loop unreadAt
private def finish := orientLink.subcall PrivateRowChronologyCm.flush
def block := (openArchive.seq walk).seq finish

@[expose] def rows (field : ℕ) (rs : List SignedRow) := rs.map (ReachedSignedViewRowCm.view field)
@[expose] def payload (field : ℕ) (rs : List SignedRow) := LedgerSelectedRowsCm.source (rows field rs)

theorem exact_rows (field : ℕ) (rs : List SignedRow) :
    rows field rs = SelectedExpandedSignedRowsCm.view rs field := by rfl

@[expose] def openPrice (rs : List SignedRow) :=
  3*(PostPeelSignedArchiveCm.stream rs).length+4+1+((PostPeelSignedArchiveCm.stream rs).length+1)

@[expose] def walkPrice (field : ℕ) (rs : List SignedRow) :=
  (rs.map (fun r => ReachedSignedViewRowCm.price field r+2)).sum+1

@[expose] def price (field : ℕ) (rs : List SignedRow) :=
  openPrice rs+1+walkPrice field rs+1+((payload field rs).length+1)

theorem opened (field : ℕ) (rs : List SignedRow) (prior : List Cell) :
    openArchive.Exec
      (bank (ReachedSignedViewRowCm.start (TreeIO.tape (num field)) [] prior)
        (PostPeelSignedArchiveCm.stream rs).reverse [])
      (bank (ReachedSignedViewRowCm.start (TreeIO.tape (num field)) (PostPeelSignedArchiveCm.stream rs) prior)
        (PostPeelSignedArchiveCm.stream rs).reverse [])
      (openPrice rs) := by
  let words := PostPeelSignedArchiveCm.stream rs
  let parked := ReachedSignedViewRowCm.start (TreeIO.tape (num field)) [] prior
  let ready := ReachedSignedViewRowCm.start (TreeIO.tape (num field)) words prior
  have copied := Block.copy_exec archiveAt dataAt (by decide)
    (m := bank parked words.reverse []) (s := bank parked words.reverse words.reverse)
    rfl rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i
        · rfl
        · exact (h rfl).elim)
  have unpacked := unpackLink.subrun (PrivateRowChronologyCm.flush_exec words [])
    (m := bank parked words.reverse words.reverse) (s := bank ready words.reverse [])
    (by intro i; cases i <;> rfl) (by intro i; cases i; rfl; exact List.append_nil _)
    (by
      rintro ((i|i)|b) h
      · rfl
      · cases i with
        | unread =>
          have found := unpackLink.forward true unreadAt rfl
          change unpackLink.fromSlot unreadAt = none at h
          rw [found] at h
          cases h
        | field | tmp | reverse | pending | views => rfl
      · cases b
        · rfl
        · have found := unpackLink.forward false dataAt rfl
          change unpackLink.fromSlot dataAt = none at h
          rw [found] at h
          cases h)
  simpa only [openArchive, copy, openPrice, words, bank, archiveAt, List.length_reverse] using copied.seq unpacked

theorem walked (field : ℕ) (rs : List SignedRow) (sealed prior : List Cell) :
    walk.Exec (bank (ReachedSignedViewRowCm.start (TreeIO.tape (num field))
      (PostPeelSignedArchiveCm.stream rs) prior) sealed [])
      (bank (ReachedSignedViewRowCm.start (TreeIO.tape (num field)) [] ((payload field rs).reverse++prior))
        sealed []) (walkPrice field rs) := by
  induction rs generalizing prior with
  | nil => exact Block.exit lap (i := unreadAt) rfl
  | cons r rs ih =>
    let xt := PostPeelSignedArchiveCm.stream rs
    let key := TreeIO.tape (num field)
    let next := (ReachedSignedViewRowCm.encoded field r).reverse ++ prior
    have one := rowLink.subrun (ReachedSignedViewRowCm.exec field r xt prior)
      (m := bank (ReachedSignedViewRowCm.start key (ReachedSignedViewRowCm.frame r++xt) prior) sealed [])
      (s := bank (ReachedSignedViewRowCm.start key xt next) sealed [])
      (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
    have started : bank (ReachedSignedViewRowCm.start key (ReachedSignedViewRowCm.frame r++xt) prior)
        sealed [] unreadAt ≠ [] := by
      change ReachedSignedViewRowCm.frame r++xt ≠ []
      simp [ReachedSignedViewRowCm.frame, Packing.segment, List.append_assoc]
    have all := Block.Exec.iter (i := unreadAt) one started (ih next)
    have priceEq : ReachedSignedViewRowCm.price field r + 2 + walkPrice field rs = walkPrice field (r::rs) := by
      simp only [walkPrice, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [priceEq] at all
    simpa only [walk, lap, next, key, xt, payload, rows, List.map_cons, SignedViewPayloadCm.archive,
      List.flatMap_cons, List.reverse_append, List.append_assoc, ReachedSignedViewRowCm.encoded,
      PostPeelSignedArchiveCm.stream, batch, ReachedSignedViewRowCm.frame] using all

theorem exec (field : ℕ) (rs : List SignedRow) :
    let sealed := (PostPeelSignedArchiveCm.stream rs).reverse
    let key := TreeIO.tape (num field)
    block.Exec (bank (ReachedSignedViewRowCm.start key [] []) sealed [])
      (bank (ReachedSignedViewRowCm.start key [] []) sealed (payload field rs))
      (price field rs) := by
  intro sealed key
  have one := opened field rs []
  have two := walked field rs sealed []
  let read := bank (ReachedSignedViewRowCm.start key [] (payload field rs).reverse) sealed []
  let done := bank (ReachedSignedViewRowCm.start key [] []) sealed (payload field rs)
  have ready : walk.Exec (bank (ReachedSignedViewRowCm.start key (PostPeelSignedArchiveCm.stream rs) []) sealed [])
      read (walkPrice field rs) := by
    simpa only [read, key, List.append_nil] using two
  have last := orientLink.subrun (PrivateRowChronologyCm.flush_exec (payload field rs) [])
    (m := read) (s := done) (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; exact List.append_nil _) (by
      rintro ((i|i)|b) h
      · rfl
      · cases i with
        | views =>
          have found := orientLink.forward false reverseAt rfl
          change orientLink.fromSlot reverseAt = none at h
          rw [found] at h
          cases h
        | field | unread | tmp | reverse | pending => rfl
      · cases b
        · rfl
        · have found := orientLink.forward true dataAt rfl
          change orientLink.fromSlot dataAt = none at h
          rw [found] at h
          cases h)
  exact (one.seq ready).seq last

end ReachedSignedViewArchiveCm

#print axioms ReachedSignedViewArchiveCm.exec
