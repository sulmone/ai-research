/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateHistoryPlanCm
public import NumericFullPrivateAcquisitionCm
public import NumericPrivateEntryCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledPrivateTraceCm
import all NumericFullPrivateTraceCm
import all PrivateAcquisitionCm

@[expose] public section

/-! The private trace's last screen status and retained rows determine
all live store fields at the completed acquisition boundary. -/
noncomputable section
namespace CofinalPrivateHistoryTraceCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (Caps zeroCounts)
open PrivateArrayQuotaMountCm (Query)
open ScheduledPrivateTraceCm (Visit jobs rawFrame station bank)
open NumericFullPrivateTraceCm (Trace lap)
open CofinalPrivateHistoryPlanCm (History empty)
open private source from ScheduledPrivateTraceCm
open private visit_exec from NumericFullPrivateTraceCm
open private calcFrames from PrivateAcquisitionCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5700000

private theorem travel {N raw : ℕ} {seed : Reduced N}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    (installed : BitYSlotControl.Installed) (ctx : T) (key : BitTape.Private.Capture.Slot.bootBand ctx=num raw)
    {caps : Caps} {visits : List (Visit seed)} {before after : List Bool}
    (trace : Trace rh grh raw seed caps visits before after)
    (history : History) (rest : List Cell) :
    let final := history.after visits
    ∃ used work,before=used++after ∧
      lap.Travel source (bank (station N history.last history.rows) (jobs ctx caps visits++rest)
        (TreeIO.tape (num N)))
        (bank (station N final.last final.rows) rest (TreeIO.tape (num N))) used work := by
  induction trace generalizing history with
  | done bits =>
    exact ⟨[],0,rfl,.refl _ _⟩
  | @step v visits before middle tail after eligible margin sample report continued ih =>
    obtain ⟨used,work,cut,one⟩ := visit_exec rh grh odd installed ctx key v eligible margin sample report
      history.last history.rows (jobs ctx caps visits++rest)
    obtain ⟨more,later,suffix,next⟩ := ih (history.record v.row v.response)
    have pending : bank (station N history.last history.rows)
        (v.frame ctx caps++(jobs ctx caps visits++rest)) (TreeIO.tape (num N)) source≠[] := by
      change (v.frame ctx caps++(jobs ctx caps visits++rest))≠[]
      simp [Visit.frame,rawFrame,List.append_assoc]
    have total := (one.travel pending).trans next
    refine ⟨used++more,work+2+later,by rw [cut,suffix,List.append_assoc],?_⟩
    change lap.Travel source
      (bank (station N history.last history.rows) ((v.frame ctx caps++jobs ctx caps visits)++rest)
        (TreeIO.tape (num N)))
      (bank (station N ((history.record v.row v.response).after visits).last
        ((history.record v.row v.response).after visits).rows) rest (TreeIO.tape (num N))) _ _
    rwa [List.append_assoc]

theorem collect (q : Query) (raw : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd q.N)
    (installed : BitYSlotControl.Installed) (ctx : T)
    (key : BitTape.Private.Capture.Slot.bootBand ctx=num raw) (caps : Caps)
    (seed : Reduced q.N) (visits : List (Visit seed))
    (amount : visits.length=PrivateArrayQuotaMountCm.raw q)
    (fixed : ∀ v∈visits,v.remaining=0 ∧ v.launched=0 ∧ v.counts=zeroCounts)
    {coins middle tail : List Bool} (margin : BitXUncut.margin q.N ≤ middle.length)
    (sample : NumericPrivateDrawCm.cursor rh grh raw q.N coins=(some seed,middle))
    (trace : Trace rh grh raw seed caps visits middle tail) :
    let final := empty.after visits
    ∃ used work,coins=used++tail ∧
      NumericFullPrivateAcquisitionCm.block.Exec (NumericFullPrivateAcquisitionCm.start q raw ctx caps)
        (NumericFullPrivateAcquisitionCm.finish q ctx caps seed final.last final.rows) used work := by
  intro final
  obtain ⟨first,_,split,shared⟩ := NumericPrivateSharedBootCm.run rh grh odd ctx caps margin sample
  obtain ⟨used,_,suffix,reached⟩ := travel rh grh odd installed ctx key trace empty []
  rw [List.append_nil] at reached
  have collected := reached.exit rfl
  rw [calcFrames q ctx caps seed visits amount fixed] at collected
  obtain ⟨work,all⟩ := NumericFullPrivateAcquisitionCm.resumed q raw ctx caps seed shared _ rfl collected
  exact ⟨first++used,work,by rw [split,suffix,List.append_assoc],all⟩

def result (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (seed : Reduced q.N) (history : History) : Store NumericPrivateEntryCm.Tape Cell :=
  let archive := NumericFullPrivateAcquisitionCm.finish q (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q))
    PrivatePlanInputCm.caps seed history.last history.rows
  let capped := history.rows.take (PrivateArrayQuotaMountCm.target q)
  let ready := PrivateArchiveCapMountCm.live archive (TreeIO.tape (PrivateQuotaPortsCm.quotas q))
      (PrivateArchiveCapCm.stream capped).reverse
  let common := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
  NumericPrivateEntryCm.bank
    (PrivateStationMountCm.bank (PrivatePlanMountCm.bank ready (Pair.setup common [] [] [])) publicState)
    (fun i=>PrivateArchiveCapMountCm.bank ready (Compact.bin (PrivateArrayQuotaMountCm.target q))
      (Compact.bin (PrivateQuotaPortsCm.retained q))
      (Arena.tally (PrivateArrayQuotaMountCm.target q - history.rows.length))
      (PrivateArchiveCapCm.stream (history.rows.drop (PrivateArrayQuotaMountCm.target q))) (.inr i))

theorem acquired (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (input : publicState .x=Compact.bin q.N) (seed : Reduced q.N) (history : History)
    {coins : List Bool} {work : ℕ}
    (ran : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q)
        (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)) PrivatePlanInputCm.caps)
      (NumericFullPrivateAcquisitionCm.finish q (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q))
        PrivatePlanInputCm.caps seed history.last history.rows) coins work) :
    ∃ paid,NumericPrivateEntryCm.block.Exec (NumericPrivateEntryCm.start q knobs probe rest publicState)
      (result q knobs probe rest publicState seed history) coins paid :=
  NumericPrivateEntryCm.reached q knobs probe rest publicState input seed history.last history.rows ran

end CofinalPrivateHistoryTraceCm

#print axioms CofinalPrivateHistoryTraceCm.collect
#print axioms CofinalPrivateHistoryTraceCm.acquired
