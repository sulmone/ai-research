/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedMainFrameCallbackCm
public import PostPeelSignedArchiveCm
public import Batteries.Tactic.OpenPrivate
import all MixedMainFrameCallbackCm
import all OrderedPhysicalPeelCm

public section

/-! The mixed callback exposes its reached signed word between peeling
and projection, so one physical copy can serve the recovery archive. -/
noncomputable section
namespace MixedMainFramePhasesCm

open BitTape hiding load
open BitXCode BitTape.Packing
open TreeIO (state tape width)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open OrderedPhysicalPeelCm (frames peeled)
open ExpandedLedgerSurveyCm (Record frame)
open LaterBandTargetLatchCm (latch missed)
open WideCompletionGateCm (eligible)
open InitialMainSignedLedgerCm (ReachedRow)
open MixedMainFrameCallbackCm (Port Resident bank work narrowSource)
open private inputLink peelLink frameLink project load copyRules peel expand answer stop armRule reset
  workFrame jobWire jobFlag savedOriginal peelWord targetRules savedGuard from MixedMainFrameCallbackCm

set_option maxRecDepth 35000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 100000

local instance : DecidableEq Port := Classical.decEq _

private def blank := Pair.setup [] [] [] []
private def armed := Pair.setup [] [] [] [.bit true]

def peelPhase := ((project.seq load).seq copyRules).seq peel

def suffix := ((expand.seq answer).seq stop).seq reset

@[expose] def signedSource : Port := .inr (.inl (.inl RetainedMainPeelCm.signed))

theorem run {N limit : ℕ} (c : Resident) (ctx : T) (field lo hi : ℕ) (source : ReachedRow N) (row : Row StampedAtom)
    (valid : source.sparse field = some row) (report : List Bool)
    (guard : c.erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report c.wide++c.narrow) row)
    {es : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)} {flagWork : ℕ}
    (seen : MixedExpandedFlagsCm.Trace c.probes
      (ExpandedSignedSplitCm.atomPart (peeled row (eligible report c.wide++c.narrow)).entries) es flagWork)
    (bound : ℕ) (codesFit : ∀ e ∈ (ExpandedSignedParityCm.expanded (peeled row (eligible report c.wide++c.narrow))
      (RetainedMainSignedJobCm.identity source) true (MainExpandedFlagsCm.terms es)
      (fun _ h=>MainExpandedFlagsCm.terms_positive _ h)).terms, e.1.size≤bound) :
    let expanded : Record := ⟨ExpandedSignedParityCm.expanded (peeled row (eligible report c.wide++c.narrow))
      (RetainedMainSignedJobCm.identity source) true (MainExpandedFlagsCm.terms es)
      (fun _ h=>MainExpandedFlagsCm.terms_positive _ h),bound,codesFit⟩
    ∃ (mid : Store Port Cell) (paid already : ℕ),
      peelPhase.Exec (ExpandedFrameWalkCm.callState (state (.pair ctx (source.output field lo hi)) true) (work c)) mid paid ∧
      mid signedSource = tape (PostPeelSignedArchiveCm.frame (peeled row (eligible report c.wide++c.narrow))) ∧
      suffix.Exec mid (ExpandedFrameWalkCm.callState (state (frame expanded) false) (work c)) already := by
  intro expanded
  let raw := source.output field lo hi
  let payload := RetainedMainSignedJobCm.job source row
  let out := peeled row (eligible report c.wide++c.narrow)
  let frameOut := frame expanded
  let idle := RetainedMainPeelCm.initial c.erasure c.wide [] c.aux []
  let live := RetainedMainPeelCm.initial c.erasure c.wide c.narrow c.aux []
  let returned := RetainedMainPeelCm.finished c.erasure c.wide report c.aux (out.tree atomTree)
  let stage (front : Store Pair.Port Cell) (p : Store RetainedMainPeelCm.Base Cell)
      (job frameWork : Store Pair.Port Cell) (saved : List Cell) :=
    bank front c (RetainedMainPeelCm.bank p job saved) frameWork
  let before := state (.pair ctx raw) true
  let projected := state raw true
  let delivered := state frameOut true
  let finished := state frameOut false
  have a := inputLink.subrun (TreeIO.one (MixedMainFrameCallbackCm.unwrap_run ctx raw))
    (m:=stage before idle armed armed []) (s:=stage projected idle armed armed [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have b := Block.move_exec (.inl .x : Port) jobWire (by nofun)
    (m:=stage projected idle armed armed []) (s:=stage armed idle (state raw true) armed []) (a:=tape raw)
    rfl rfl rfl rfl (by
      rintro (p|(((_|(i|u))|(j|f))|z)) outside inside
      · cases p <;> first | rfl | exact (outside rfl).elim
      · rfl
      · cases i <;> first | rfl | exact (inside rfl).elim
      · cases u; rfl
      · rfl
      · cases f <;> rfl
      · cases z; rfl)
  have rules := Block.copy_exec narrowSource targetRules (by nofun)
    (m:=stage armed idle (state raw true) armed []) (s:=stage armed live (state raw true) armed [])
    (a:=frames atomTree c.narrow) rfl rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases f <;> rfl
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have peeledRun := RetainedMainPeelCm.run field lo hi source row valid c.erasure c.wide c.narrow report c.aux guard fits
  have d := peelLink.subrun peeledRun (m:=stage armed live (state raw true) armed [])
    (s:=stage armed returned blank armed (tape payload))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|((_|(_|b))|_)) h
      · rfl
      · cases h
      · rfl
      · cases b <;> rfl
      · rfl)
  have frameRun := MixedPeeledFrameCm.run (RetainedMainPeelCm.bank returned blank (tape payload))
    source row out c.probes rfl rfl seen bound codesFit
  have e := frameLink.subrun frameRun (m:=stage armed returned blank armed (tape payload))
    (s:=stage armed returned blank (state frameOut true) (tape payload))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h; rfl; cases h; rfl)
  have f := Block.move_exec workFrame (.inl .x : Port) (by nofun)
    (m:=stage armed returned blank (state frameOut true) (tape payload))
    (s:=stage delivered returned blank armed (tape payload)) (a:=tape frameOut)
    rfl rfl rfl rfl (by
      rintro (p|((_|(j|b))|_)) h g
      · cases p <;> first | rfl | exact (g rfl).elim
      · rfl
      · cases j <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl
      · rfl)
  have g := Block.clear_exec (.inl .second : Port)
    (m:=stage delivered returned blank armed (tape payload)) (s:=stage finished returned blank armed (tape payload))
    (a:=[.bit true]) rfl rfl (by
      rintro (p|_) h
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl)
  let bare := WidePeelFromErasureCm.bank c.erasure
    (WideNarrowPeelGateCm.bank (WideNarrowRuleWireCm.bank (Walk.place [] c.aux [])
      (Walk.bank [] [] [] [] [])) (frames atomTree c.wide) (latch (missed report)))
  have h := Block.clear_exec savedOriginal
    (m:=stage finished returned blank armed (tape payload)) (s:=stage finished returned blank armed [])
    (a:=tape payload) rfl rfl (by
      rintro (_|(((_|(_|u))|(_|b))|_)) no
      · rfl
      · rfl
      · rfl
      · cases u; exact (no rfl).elim
      · rfl
      · cases b <;> rfl
      · rfl)
  have j := Block.clear_exec peelWord (m:=stage finished returned blank armed []) (s:=stage finished bare blank armed [])
    (a:=tape (out.tree atomTree)) rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases f <;> rfl
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have k := Block.clear_exec savedGuard (m:=stage finished bare blank armed []) (s:=stage finished idle blank armed [])
    (a:=latch (missed report)) rfl rfl (by
      rintro (_|((((e|((a|p)|f))|(j|u))|(fx|v))|z)) h
      · rfl
      · rfl
      · rfl
      · rfl
      · cases f <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases u; rfl
      · rfl
      · cases v <;> rfl
      · cases z; rfl)
  have resetFlag : (Order.Control.one armRule).Exec (stage finished idle blank armed [])
      (stage finished idle armed armed []) 1 := by
    apply Order.Control.exec
    rintro (_|(((_|(p|u))|(_|b))|z))
    · rfl
    · rfl
    · cases p <;> rfl
    · cases u; rfl
    · rfl
    · cases b <;> rfl
    · cases z; rfl
  have cleaned := ((h.seq j).seq k).seq resetFlag
  exact ⟨_,_,_,((a.seq b).seq rules).seq d,rfl,((e.seq f).seq g).seq cleaned⟩

end MixedMainFramePhasesCm

#print axioms MixedMainFramePhasesCm.run
