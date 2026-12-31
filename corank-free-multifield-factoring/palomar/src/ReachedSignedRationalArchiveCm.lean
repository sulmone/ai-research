/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedSignedRationalRowCm
public import ReachedSignedViewArchiveCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedViewArchiveCm

public section

/-! Build the rational picker view directly from the same sealed
post-peel rows as the multifield recovery, in their original order. -/
noncomputable section
namespace ReachedSignedRationalArchiveCm

open BitTape BitXCode BitTape.Packing
open PostPeelSignedArchiveCm (SignedRow)
open ReachedSignedViewArchiveCm (Tape bank dataAt archiveAt openPrice openArchive)
open ReachedSignedRationalRowCm (source)
open private rowLink unreadAt reverseAt orientLink finish from ReachedSignedViewArchiveCm

set_option maxRecDepth 30000
set_option maxHeartbeats 5200000

@[expose] def rows (rs : List SignedRow) := rs.map source
@[expose] def payload (rs : List SignedRow) := LedgerSelectedRowsCm.source (ReachedSignedEvaluatorCm.view (rows rs))
@[expose] def privateKey := TreeIO.tape (num 0)
private def lap := rowLink.subcall ReachedSignedRationalRowCm.block
def walk := lap.loop unreadAt
def block := (openArchive.seq walk).seq finish

@[expose] def steps (rs : List SignedRow) := (rs.map (fun r => ReachedSignedRationalRowCm.price r+2)).sum+1
@[expose] def total (rs : List SignedRow) := openPrice rs+1+steps rs+1+((payload rs).length+1)

theorem walked (rs : List SignedRow) (sealed prior : List Cell) :
    walk.Exec (bank (ReachedSignedViewRowCm.start privateKey (PostPeelSignedArchiveCm.stream rs) prior) sealed [])
      (bank (ReachedSignedViewRowCm.start privateKey [] ((payload rs).reverse++prior)) sealed []) (steps rs) := by
  induction rs generalizing prior with
  | nil => exact Block.exit lap (i:=unreadAt) rfl
  | cons r rs ih =>
    let rest := PostPeelSignedArchiveCm.stream rs
    let next := (ReachedSignedRationalRowCm.encoded r).reverse++prior
    have one := rowLink.subrun (ReachedSignedRationalRowCm.reached 0 r rest prior)
      (m:=bank (ReachedSignedViewRowCm.start privateKey (ReachedSignedViewRowCm.frame r++rest) prior) sealed [])
      (s:=bank (ReachedSignedViewRowCm.start privateKey rest next) sealed [])
      (fun _=>rfl) (fun _=>rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
    have active : bank (ReachedSignedViewRowCm.start privateKey (ReachedSignedViewRowCm.frame r++rest) prior) sealed [] unreadAt ≠ [] := by
      change ReachedSignedViewRowCm.frame r++rest ≠ []
      simp [ReachedSignedViewRowCm.frame, Packing.segment, List.append_assoc]
    have all := Block.Exec.iter (i:=unreadAt) one active (ih next)
    have billed : ReachedSignedRationalRowCm.price r+2+steps rs = steps (r::rs) := by
      simp only [steps,List.map_cons,List.sum_cons,Nat.add_assoc]
    rw [billed] at all
    simpa only [walk,lap,next,rest,payload,rows,ReachedSignedEvaluatorCm.view,List.map_cons,
      SignedViewPayloadCm.archive,List.flatMap_cons,List.reverse_append,List.append_assoc,ReachedSignedRationalRowCm.encoded,
      ReachedSignedRationalRowCm.view,PostPeelSignedArchiveCm.stream,batch,ReachedSignedViewRowCm.frame] using all

theorem reached (rs : List SignedRow) :
    let sealed := (PostPeelSignedArchiveCm.stream rs).reverse
    block.Exec (bank (ReachedSignedViewRowCm.start privateKey [] []) sealed [])
      (bank (ReachedSignedViewRowCm.start privateKey [] []) sealed (payload rs)) (total rs) := by
  intro sealed
  let got := bank (ReachedSignedViewRowCm.start privateKey [] (payload rs).reverse) sealed []
  let done := bank (ReachedSignedViewRowCm.start privateKey [] []) sealed (payload rs)
  have first := ReachedSignedViewArchiveCm.opened 0 rs []
  have read : walk.Exec (bank (ReachedSignedViewRowCm.start privateKey (PostPeelSignedArchiveCm.stream rs) []) sealed [])
      got (steps rs) := by simpa only [got,List.append_nil] using walked rs sealed []
  have last := orientLink.subrun (PrivateRowChronologyCm.flush_exec (payload rs) [])
    (m:=got) (s:=done) (by intro i; cases i <;> rfl)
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
  exact (first.seq read).seq last

end ReachedSignedRationalArchiveCm

#print axioms ReachedSignedRationalArchiveCm.reached
