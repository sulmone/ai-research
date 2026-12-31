/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupQueueCm

@[expose] public section

/-! Count the reached accepted rational rows and charge the actual
field-by-field traversal of that same retained census. -/
noncomputable section
namespace NarrowActualCensusChargesCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width tape state)
open NarrowCensusFieldMountCm (entries)

set_option autoImplicit false
set_option maxRecDepth 31500
set_option maxHeartbeats 5100000

theorem entries_count (i : ℕ) (answers : List (Option (T×T))) :
    (entries i answers).length=answers.countP Option.isSome := by
  induction answers generalizing i with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [entries,ih]

inductive SweepPaid (screen : Draw.Block Pair.Port) (template : T) (bound : ℕ) :
    {xs ys : List T} → {w : Stream} → {bits : List Bool} → {work : ℕ} →
      NarrowCarrierSweepCm.Trace screen template xs ys w bits work → Prop
  | done (w : Stream) : SweepPaid screen template bound (.done w)
  | next {x y : T} {xs ys : List T} {w : Stream} {bits suffix : List Bool} {work rest : ℕ}
      {run : screen.Exec (state (.pair template x) true) (state y false) bits work}
      {cover : Draw.Covers w 0 bits}
      {later : NarrowCarrierSweepCm.Trace screen template xs ys (Fair.drop bits.length w) suffix rest}
      (row : NarrowCarrierSweepCm.fee x template y work+2≤bound)
      (tail : SweepPaid screen template bound later) : SweepPaid screen template bound (.next run cover later)

theorem sweep {screen : Draw.Block Pair.Port} {template : T} {xs ys : List T}
    {w : Stream} {bits : List Bool} {work bound : ℕ}
    {reached : NarrowCarrierSweepCm.Trace screen template xs ys w bits work}
    (paid : SweepPaid screen template bound reached) : work≤xs.length*bound := by
  induction paid with
  | done => simp
  | next row tail ih =>
    rw [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add row ih).trans_eq (Nat.add_comm _ _)

private theorem archiveLength (xs : List T) (B : ℕ) (fits : ∀ x∈xs,width x≤B) :
    (FieldArchiveDecodeCm.archive xs).length≤xs.length*B := by
  induction xs with
  | nil => simp [FieldArchiveDecodeCm.archive]
  | cons x rest ih =>
    have first := fits x List.mem_cons_self
    have later := ih (fun a h=>fits a (List.mem_cons_of_mem _ h))
    simp only [FieldArchiveDecodeCm.archive,List.flatMap_cons,List.length_append,TreeIO.tape_len,
      List.length_cons,Nat.succ_mul] at later ⊢
    omega

def perField (count widthBound fieldBound perCarrier : ℕ) :=
  count*(5*widthBound+3+perCarrier)+3*fieldBound+20

theorem field_fee (xs : List T) (field : T) (work widthBound fieldBound perCarrier : ℕ)
    (widths : ∀ x∈xs,width x≤widthBound) (fieldWidth : width field≤fieldBound)
    (paid : work≤xs.length*perCarrier) :
    NarrowCensusFieldsCm.fee xs field work+2≤perField xs.length widthBound fieldBound perCarrier := by
  have raw := archiveLength xs widthBound widths
  have framed := BitTape.Packing.batch_length id xs widths
  have exact : xs.length*(5*widthBound+3+perCarrier)=
      5*(xs.length*widthBound)+3*xs.length+xs.length*perCarrier := by ring
  unfold perField NarrowCensusFieldsCm.fee NarrowCensusFieldsCm.loadFee NarrowCensusFieldsCm.resetFee NarrowCensusReuseCm.fee
  rw [Nat.mul_add,Nat.mul_one] at framed
  rw [TreeIO.tape_len,exact]
  omega

inductive FieldsPaid (screen : Draw.Block Pair.Port) (xs : List T) (fieldBound perCarrier : ℕ) :
    {fields : List T} → {groups : List (List T)} → {w : Stream} → {bits : List Bool} → {work : ℕ} →
      NarrowCensusFieldsCm.Trace screen xs fields groups w bits work → Prop
  | done (w : Stream) : FieldsPaid screen xs fieldBound perCarrier (.done w)
  | next {field : T} {fields screened : List T} {groups : List (List T)} {w : Stream}
      {used later : List Bool} {work remaining : ℕ}
      {pass : NarrowCarrierSweepCm.Trace screen field xs screened w used work}
      {tail : NarrowCensusFieldsCm.Trace screen xs fields groups (Fair.drop used.length w) later remaining}
      (fieldWidth : width field≤fieldBound) (each : SweepPaid screen field perCarrier pass)
      (rest : FieldsPaid screen xs fieldBound perCarrier tail) : FieldsPaid screen xs fieldBound perCarrier (.next pass tail)

theorem fields {screen : Draw.Block Pair.Port} {xs fields : List T} {groups : List (List T)}
    {w : Stream} {bits : List Bool} {work widthBound fieldBound perCarrier : ℕ}
    {reached : NarrowCensusFieldsCm.Trace screen xs fields groups w bits work}
    (widths : ∀ x∈xs,width x≤widthBound) (paid : FieldsPaid screen xs fieldBound perCarrier reached) :
    work≤fields.length*perField xs.length widthBound fieldBound perCarrier := by
  induction paid with
  | done => simp
  | @next field fields screened groups w used later work remaining pass tail fieldWidth each rest ih =>
    have head := field_fee xs field work widthBound fieldBound perCarrier widths fieldWidth (sweep each)
    rw [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add head ih).trans_eq (Nat.add_comm _ _)

theorem capped_fields {screen : Draw.Block Pair.Port} {answers : List (Option (T×T))} {fields : List T}
    {groups : List (List T)} {w : Stream} {bits : List Bool} {work cap widthBound fieldBound perCarrier : ℕ}
    {reached : NarrowCensusFieldsCm.Trace screen (entries 0 answers) fields groups w bits work}
    (capFits : answers.countP Option.isSome≤cap) (widths : ∀ x∈entries 0 answers,width x≤widthBound)
    (paid : FieldsPaid screen (entries 0 answers) fieldBound perCarrier reached) :
    work≤fields.length*perField cap widthBound fieldBound perCarrier := by
  have count : (entries 0 answers).length≤cap := (entries_count 0 answers).le.trans capFits
  apply (NarrowActualCensusChargesCm.fields widths paid).trans
  apply Nat.mul_le_mul_left
  unfold perField
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _) _

end NarrowActualCensusChargesCm

#print axioms NarrowActualCensusChargesCm.entries_count
#print axioms NarrowActualCensusChargesCm.capped_fields
