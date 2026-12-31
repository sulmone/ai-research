/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryCallbackCm
public import Batteries.Tactic.OpenPrivate
import all NarrowOddHistoryCallbackCm

@[expose] public section

/-! The original odd callback's producer, multiarchive search, exact
cleanup and scratch sweep have additive measured work. -/
noncomputable section
namespace NarrowOddCallbackBillCm

open BitTape Filter BitYBackend
open NarrowHistoryDensePortsCm (History)
open NarrowOddHistoryCallbackCm (Base Extra Tape legacy search callback expanded)
open private keepBase from NarrowOddHistoryCallbackCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 182000

theorem reached (produce : Draw.Block Base) (late : Bool) (before : History→List Cell)
    {armed : Store Base Cell} {u : List Bool} {prefixWork settleWork : ℕ}
    (prepared : (NarrowOddHistoryCallbackCm.prefix produce).Exec (Block.fill NarrowHistoryDensePortsCm.Scratch before) armed u prefixWork)
    {settled : Store Tape Cell}
    (work : (search late).Exec (Block.fill Extra armed) settled settleWork)
    (cap : ℕ) (space : ∀ i : Extra,(settled (.inr i)).length ≤ cap) :
    let base := fun i=>settled (.inl i)
    let final := NarrowHistoryDenseCleanCm.result base
    (callback produce late).Exec before final u
      (prefixWork+1+settleWork+1+NarrowHistoryDenseCleanCm.price base+1+(cap+1)) := by
  intro base final
  have a := legacy.drawRun prepared
    (m:=Block.fill Extra (Block.fill NarrowHistoryDensePortsCm.Scratch before)) (s:=Block.fill Extra armed)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := legacy.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · rfl)
  let clean := Sum.elim (Block.fill NarrowHistoryDensePortsCm.Scratch final)
    (fun i : Extra=>settled (.inr i))
  have b := legacy.subrun (NarrowHistoryDenseCleanCm.reached base) (m:=settled) (s:=clean)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have bad := legacy.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · rfl)
  have c := Sweep.exec keepBase clean cap (by
    rintro (_|i) no
    · cases no
    · exact space i)
  have finish : Sweep.retain keepBase clean=Block.fill Extra (Block.fill NarrowHistoryDensePortsCm.Scratch final) := by
    funext p
    rcases p with i|i <;> rfl
  rw [finish] at c
  have run := ((a.seq work.draw).seq b.draw).seq c.draw
  have cooked := BitTape.Private.hide_exec (P:=expanded produce late) (by
    simpa only [expanded,NarrowOddHistoryCallbackCm.wipe,List.append_nil] using run)
  exact BitTape.Private.hide_exec cooked

theorem rate {X : ℕ → Type} {a : ℝ} (produceWork source fence dense commit clean sweep : Cost X)
    (produce : Rate a produceWork) (src : Rate a source) (fenceRate : Rate a fence) (lookup : Rate a dense)
    (writes : Rate a commit) (cleanRate : Rate a clean) (sweepRate : Rate a sweep) :
    Rate a (fun N x => produceWork N x+1+(1+1+source N x+1+fence N x+1+dense N x+1+commit N x)+
      1+clean N x+1+(sweep N x+1)) := by
  let one : Rate a (fun _ _ => 1 : Cost X) := (Rate.c (X:=X) 1).widen produce.sign
  have sources := ((one.add one).add src).add one
  have bounded := ((sources.add fenceRate).add one).add lookup
  have committed := (bounded.add one).add writes
  exact (((((produce.add one).add committed).add one).add cleanRate).add one).add (sweepRate.add one)

end NarrowOddCallbackBillCm

#print axioms NarrowOddCallbackBillCm.reached
#print axioms NarrowOddCallbackBillCm.rate
