/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowArchiveOrdinalCm
public import AcceptedFieldArchiveCm

public section

/-! Assign compact ordinals only to accepted raw coefficient rows. -/
noncomputable section
namespace NarrowAcceptedOrdinalCm

open BitTape BitXCode BitYCost BitTape.Packing
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)

set_option maxRecDepth 33000
set_option maxHeartbeats 4700000

private def next := T.app (.literal NarrowArchiveOrdinalCm.program) T.arg
private def skip := ((T.literal .nil).mk T.arg.snd).mk (.literal (.bit false))
private def body := T.branch T.arg.fst.fst.fst skip
  (T.branch T.arg.fst.fst.fst.snd next skip)

def program : T := .pair body .nil
def block := Walk.block program
@[expose] def visits (i : ℕ) := NarrowArchiveOrdinalCm.visits i+32
@[expose] def raw (y : T) := T.pair y .nil

@[expose] def keep {N n : ℕ} : Outcome N (Accepted n) → Bool
  | .row _=>true
  | _=>false

theorem counted {N n : ℕ} {o : Outcome N (Accepted n)} {y : T}
    (valid : OutcomeR N (Strong n) o y) (i : ℕ) :
    Call program (.pair (raw y) (num i))
      (.pair (.pair (Walk.cells (if keep o then segment (num i) else []))
        (num (i+(keep o).toNat))) (.bit false)) (visits i) := by
  apply Call.body
  let e := TreeIO.frame body (.pair (raw y) (num i)) .nil
  have arg : Within .arg e (.pair (raw y) (num i)) 2 := .arg
  have tag := arg.left.left.fst
  have no := ((Within.literal (y:=T.nil)).mk arg.right).mk (Within.literal (y:=T.bit false))
  have yes := (NarrowArchiveOrdinalCm.counted (raw y) i).run (Within.literal (y:=NarrowArchiveOrdinalCm.program)) arg
  cases o with
  | failed =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,skip,keep,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero,Walk.cells]
      using (tag.no no).mono (j:=visits i) (by unfold visits NarrowArchiveOrdinalCm.visits; omega)
  | factor d ok =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,skip,keep,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero,Walk.cells]
      using (tag.yes (tag.right.yes no)).mono (j:=visits i)
        (by unfold visits NarrowArchiveOrdinalCm.visits; omega)
  | row a =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,next,skip,keep,ite_true,Bool.toNat_true] using
      (tag.yes (tag.right.no yes)).mono (j:=visits i) (by unfold visits; omega)

@[expose] def numeric (M i : ℕ) := visits i≤M ∧ TreeIO.width (num i)≤M ∧
  TreeIO.width (num (i+1))≤M ∧ (segment (num i)).length≤M

theorem numbered {N n : ℕ} {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (i M : ℕ)
    (wide : ∀ r∈rows,TreeIO.width (raw r)≤M)
    (fits : ∀ j, i ≤ j → j ≤ i+(AcceptedFieldArchiveCm.accepted outs).length → numeric M j) :
    let count := (AcceptedFieldArchiveCm.accepted outs).length
    block.Exec (Walk.place (batch raw rows) (num i) [])
      (Walk.place (CompactIndexedSourceScanCm.records (List.range' i count)) (num (i+count)) [])
      (Walk.price program M rows.length) := by
  intro count
  apply Walk.Rounds.exec
  induction valid generalizing i with
  | nil => exact .stop _
  | @cons o y os ys relation tail ih =>
    let j := i+(keep o).toNat
    let accepted := (AcceptedFieldArchiveCm.accepted os).length
    have length : (AcceptedFieldArchiveCm.accepted (o::os)).length=(keep o).toNat+accepted := by
      cases o <;> simp [AcceptedFieldArchiveCm.accepted,keep,accepted,Nat.add_comm]
    obtain ⟨fee,room,after,written⟩ := fits i le_rfl (Nat.le_add_right _ _)
    have room' : TreeIO.width (num j)≤M := by
      cases flag : keep o
      · simpa only [j,flag,Bool.toNat_false,Nat.add_zero] using room
      · simpa only [j,flag,Bool.toNat_true] using after
    have frameFits : (if keep o then segment (num i) else []).length≤M := by
      cases keep o <;> simp [written]
    have one : Walk.Step program M (raw y) (num i) (if keep o then segment (num i) else []) (num j) :=
      ⟨_,counted relation i,fee,wide _ List.mem_cons_self,room,room',frameFits⟩
    have advance : i+(AcceptedFieldArchiveCm.accepted (o::os)).length=j+accepted := by
      rw [length]; exact (Nat.add_assoc _ _ _).symm
    have rest := ih j (fun r h=>wide r (List.mem_cons_of_mem _ h)) (by
      intro a lower upper
      exact fits a ((Nat.le_add_right _ _).trans lower) (advance.symm ▸ upper))
    have numbers : CompactIndexedSourceScanCm.records (List.range' i ((keep o).toNat+accepted)) =
        (if keep o then segment (num i) else [])++CompactIndexedSourceScanCm.records (List.range' j accepted) := by
      cases flag : keep o
      · simp [flag,j]
      · rw [Bool.toNat_true,Nat.add_comm 1 accepted,List.range'_succ]
        simp [j,flag,CompactIndexedSourceScanCm.records]
    change Walk.Rounds program M (batch raw (y::ys)) (num i)
      (CompactIndexedSourceScanCm.records (List.range' i (AcceptedFieldArchiveCm.accepted (o::os)).length))
      (num (i+(AcceptedFieldArchiveCm.accepted (o::os)).length)) (y::ys).length
    rw [advance,length,numbers]
    exact .step one rest

end NarrowAcceptedOrdinalCm

#print axioms NarrowAcceptedOrdinalCm.counted
#print axioms NarrowAcceptedOrdinalCm.numbered
