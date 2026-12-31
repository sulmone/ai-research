/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalDriverLayoutCm
public import ExactAuxPlanMountCm
public import HistoryBandRollCm
public import Batteries.Tactic.OpenPrivate
import all CofinalDriverLayoutCm

public section

/-! The grouped setup already computed the exact numeric band packet.
Copy that packet into the existing band-job compiler and open the
first job before invoking the history callback. -/
noncomputable section
namespace CofinalHistoryJobsMountCm

open BitTape BitXCode
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection injection_off overlay overlay_at overlay_off)
open private shared from CofinalDriverLayoutCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 175000

abbrev Tape := CofinalDriverLayoutCm.Tape
abbrev History := HistoryDemandLiveInputCm.Port
abbrev Runtime := CorrectedRuntimeBandQueueCm.Port
abbrev Scratch := Pair.Port ⊕ Unit
abbrev Full := Tape ⊕ Scratch

local instance : DecidableEq Full := Classical.decEq _

@[expose] def groupBands : CofinalGroupedAuxCm.Carrier := .inl (.inl (.inl (.inl .bands)))

@[expose] def mainBands : CofinalMainSignedSchedulerCm.Tape :=
  CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort groupBands))

@[expose] def bandsAt : Tape := .inr (.inl mainBands)

theorem main_source : CofinalDriverLayoutCm.mainPort mainBands=bandsAt := by
  unfold CofinalDriverLayoutCm.mainPort shared
  have miss : ¬∃ i,CofinalDriverLayoutCm.mainCompact i=mainBands := by
    rintro ⟨i,h⟩
    cases i <;> cases h
  exact dite_eq_right miss

@[expose] def historyAt (i : History) : Tape := .inr (.inr (.inl (.inl i)))
@[expose] def runtimeAt (i : Runtime) : Tape := historyAt (.inl (.inl (.inr i)))

theorem receipt_at : historyAt (.inl HistoryDemandLiveInputCm.mainLedger)=
    (.inr CofinalMainReceiptMountCm.historyAt : Tape) := by rfl

theorem runtime_injective : Function.Injective runtimeAt := by
  intro i j h
  exact Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))))

private def runtime := injection runtimeAt runtime_injective
private def history := injection historyAt
  (fun _ _ h=>Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))))

private def jobPort : RunBandPlanCm.Port → Full
  | .inl i=>.inl (runtimeAt i)
  | .inr i=>.inr i

private def jobsLink := injection jobPort (by
  rintro (i|i) (j|j) h
  · have eq := Sum.inl.inj h
    have left := runtime.forward i (runtimeAt j) (congrArg some eq)
    have right := runtime.forward j (runtimeAt j) rfl
    exact congrArg Sum.inl (Option.some.inj (left.symm.trans right))
  · cases h
  · cases h
  · cases h; rfl)

private def planAt : Full := .inr (.inr ())
private def copy := Block.copy (.inl bandsAt : Full) planAt (by nofun)
private def clear := Block.clear planAt
private def inside := (copy.seq (jobsLink.subcall ExactAuxPlanMountCm.block)).seq clear

def load : Block Tape := BitTape.Mod.Mount.hide inside

def openFirst : Block Tape := history.subcall HistoryBandRollCm.openBlock

def block : Block Tape := load.seq openFirst

@[expose] def historyView (m : Store Tape Cell) : Store History Cell := fun i=>m (historyAt i)

@[expose] def runtimeView (m : Store Tape Cell) : Store Runtime Cell := fun i=>m (runtimeAt i)

def historyOut (m : Store Tape Cell) (h : Store History Cell) : Store Tape Cell := overlay history m h

def loadedWith (m : Store Tape Cell) (r : Store Runtime Cell) : Store Tape Cell := overlay runtime m r

private def carry (m : Store Tape Cell) (plan : List Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim RunBandPlanCm.emptyPair (fun _=>plan))

private theorem noRuntime (p : Tape) (off : jobsLink.fromSlot (.inl p)=none) : runtime.fromSlot p=none := by
  apply injection_off
  intro i same
  have here : jobsLink.toSlot (.inl i)=some (.inl p) := congrArg (fun x : Tape=>some (Sum.inl x : Full)) same
  cases (off.symm.trans (jobsLink.forward (.inl i) (.inl p) here))

theorem loaded (m : Store Tape Cell) (p : CofinalAuxInputCm.Plan)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (prior past provenance : List Cell)
    (read : m bandsAt=tape (CofinalAuxInputCm.output p).left)
    (resident : runtimeView m=CorrectedRuntimeBandQueueCm.input c s is [] prior past provenance) :
    let jobs := ExactAuxJobListCm.jobs p.numeric p.bands
    let r := CorrectedRuntimeBandQueueCm.input c s is jobs prior past provenance
    let initial := tape (CofinalAuxInputCm.output p).left
    let encoded := tape (ExactAuxJobListCm.output p.numeric p.bands)
    load.Exec m (loadedWith m r)
      ((3*initial.length+4)+1+ExactAuxPlanMountCm.fee p+1+(encoded.length+2)) := by
  intro jobs r initial encoded
  let out := loadedWith m r
  have moved : copy.Exec (Block.fill Scratch m) (carry m initial) (3*initial.length+4) :=
    Block.copy_exec _ _ _ read rfl rfl (by
      rintro (_|(q|⟨⟩)) off
      · rfl
      · cases q <;> rfl
      · exact (off rfl).elim)
  have wrote := jobsLink.subrun (ExactAuxPlanMountCm.reached p c s is prior past provenance)
    (m:=carry m initial) (s:=carry out encoded)
    (by rintro (i|i); exact congrFun resident.symm i; rfl)
    (by rintro (i|i); exact (overlay_at runtime m r (i:=i) rfl).symm; rfl)
    (by
      rintro (a|a) off
      · exact (overlay_off runtime m r (noRuntime a off)).symm
      · rcases a with (q|⟨⟩)
        · rfl
        · cases (off.symm.trans (jobsLink.forward (.inr (.inr ())) planAt rfl)))
  have clearPlan : clear.Exec (carry out encoded) (Block.fill Scratch out) (encoded.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (_|(q|⟨⟩)) off
      · rfl
      · cases q <;> rfl
      · exact (off rfl).elim)
  exact BitTape.Mod.Mount.hide_exec ((moved.seq wrote).seq clearPlan)

/-- This receipt starts the first callback with the first numbered band
already opened. The later jobs remain in physical queue order. -/
theorem opened {first next : Store History Cell} {work : ℕ}
    (m : Store Tape Cell) (run : HistoryBandRollCm.openBlock.Exec first next work)
    (ready : historyView m=first) :
    openFirst.Exec m (historyOut m next) work := by
  apply history.subrun run
  · intro i
    exact congrFun ready.symm i
  · intro i
    exact (overlay_at history m next (i:=i) rfl).symm
  · intro i missing
    exact (overlay_off history m next missing).symm

theorem continued (m : Store Tape Cell) (p : CofinalAuxInputCm.Plan)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (prior past provenance : List Cell) (j : CorrectedRuntimeBandQueueCm.Job)
    (js : List CorrectedRuntimeBandQueueCm.Job)
    (read : m bandsAt=tape (CofinalAuxInputCm.output p).left)
    (resident : runtimeView m=CorrectedRuntimeBandQueueCm.input c s is [] prior past provenance)
    (schedule : ExactAuxJobListCm.jobs p.numeric p.bands=j::js)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (older frontier : List CorrectedPrivateSurveyCm.Public)
    (start : historyView (loadedWith m (CorrectedRuntimeBandQueueCm.input c s is (j::js)
        prior past provenance)) = NarrowHistoryRollCm.state seed c s is (j::js) older frontier [] [] provenance false) :
    let r := CorrectedRuntimeBandQueueCm.input c s is (j::js) prior past provenance
    let first := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seed c s is j js older frontier [] [] provenance false) [] []
    ∃ work,block.Exec m (historyOut (loadedWith m r) first) work := by
  intro r first
  have queued := loaded m p c s is prior past provenance read resident
  dsimp only at queued
  rw [schedule] at queued
  have step := HistoryBandRollCm.opened seed c s is j js older frontier [] [] provenance false
  exact ⟨_,queued.seq (opened (loadedWith m r) step start)⟩

end CofinalHistoryJobsMountCm

#print axioms CofinalHistoryJobsMountCm.main_source
#print axioms CofinalHistoryJobsMountCm.loaded
#print axioms CofinalHistoryJobsMountCm.continued
