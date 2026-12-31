/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedSourcesLiveCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMixedSourcesLiveCm
import all CofinalWinningMixedCm
public import CofinalWinningRecoveryBootCm

@[expose] public section

/-! Rebuild the final ordinal and parity layout from physically
preserved cursor, stamp, archive and mixed callable inputs. -/
noncomputable section
namespace CofinalMixedEndLiveCm

open BitTape BitXCode
open TreeIO (state tape)
open ExpandedRadixRecoveryCm (overlay_at overlay_off injection_off)
open CofinalWinningMixedCm (Full packetAt residentAt store)
open CofinalMixedInstallExecCm (Tape Input archived booked bundled measured withContexts withRadix withScalar booted cleared withOrdinals)
open CofinalMixedInstallBuffersCm (joinedView joined_exact write away at_write)
open CofinalMixedInstallJunctionsCm (call_exact call_aside context_exact contextView bootView residentView ordinalInput ordinalResult)
open CofinalWinningMixedCm (pairAt callAt joinedPort)
open private contextLink contextPort bootLink bootPort from CofinalWinningMixedCm
open CofinalWinningRecoveryBootCm (publicAt)
open private measured_aside from CofinalMixedSourcesLiveCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 178000

private theorem artifact_aside (s : Store Full Cell) (x : Input) (p : Full)
    (context : ∀ i,contextPort i≠p) (boot : ∀ i,bootPort i≠p) (packet : p≠packetAt) :
    cleared s x p=measured s x p :=
  (away _ _ _ _ packet).trans ((overlay_off bootLink _ _ (injection_off _ _ boot)).trans
    (overlay_off contextLink _ _ (injection_off _ _ context)))

private theorem resident_before (s : Store Full Cell) (x : Input) (p : CofinalPostNarrowArchiveCm.Resident)
    (notCounts : p≠.inr .counts) : cleared s x (residentAt p)=measured s x (residentAt p) := by
  have contextResult := context_exact (measured s x)
    (CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed
      (fun q => contextView (measured s x) (.inl q)) x.packet) (tape x.packet))
    (.inl (.inr p))
  change withContexts s x (residentAt p)=_ at contextResult
  have apart : (.inr p : CofinalPostNarrowArchiveCm.Joined)≠CofinalCRTContextMountCm.counts :=
    fun eq=>notCounts (Sum.inr.inj eq)
  have noRec : (.inr p : CofinalPostNarrowArchiveCm.Joined)≠CofinalCRTContextMountCm.recipe := by nofun
  have noRat : (.inr p : CofinalPostNarrowArchiveCm.Joined)≠CofinalCRTContextMountCm.rational := by nofun
  have source : withContexts s x (residentAt p)=measured s x (residentAt p) := by
    rw [contextResult]
    dsimp only [Sum.elim, CofinalCRTContextMountCm.bank, CofinalCRTContextMountCm.installed,
      CofinalCRTContextMountCm.write]
    rw [ite_eq_right noRat, ite_eq_right apart, ite_eq_right noRec]
    rfl
  exact (away (booted s x) packetAt (residentAt p) [] (by nofun)).trans
    ((overlay_off bootLink _ _ (injection_off _ _ (by rintro (_|⟨⟩) <;> nofun))).trans source)

theorem resident_counts (s : Store Full Cell) (x : Input) :
    cleared s x (residentAt (.inr .counts))=tape x.resident.mixed.counts := by
  have h := context_exact (measured s x)
    (CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed
      (fun q => contextView (measured s x) (.inl q)) x.packet) (tape x.packet))
    (.inl CofinalCRTContextMountCm.counts)
  change contextView (withContexts s x) (.inl CofinalCRTContextMountCm.counts) = _ at h
  have noRat : CofinalCRTContextMountCm.counts≠CofinalCRTContextMountCm.rational := by nofun
  have copied : withContexts s x (residentAt (.inr .counts))=tape x.resident.mixed.counts := by
    change contextView (withContexts s x) (.inl CofinalCRTContextMountCm.counts)=_
    rw [h]
    dsimp only [Sum.elim, CofinalCRTContextMountCm.bank, CofinalCRTContextMountCm.installed,
      CofinalCRTContextMountCm.write]
    rw [ite_eq_right noRat, ite_eq_left rfl]
    rfl
  exact (away (booted s x) packetAt (residentAt (.inr .counts)) [] (by nofun)).trans
    ((overlay_off bootLink _ _ (injection_off _ _ (by rintro (_|⟨⟩) <;> nofun))).trans copied)

theorem ordinals_write (s : Store Full Cell) (x : Input) :
    (withOrdinals s x) (residentAt (.inr .ordinals))=tape (.pair (num x.privateCount) (num x.high)) :=
  at_write _ _ _

theorem ordinals_aside (s : Store Full Cell) (x : Input) (p : CofinalPostNarrowArchiveCm.Resident)
    (apart : p≠.inr .ordinals) : withOrdinals s x (residentAt p)=cleared s x (residentAt p) := by
  let dst := residentAt (.inr .ordinals)
  have outside : residentAt p≠dst := fun eq=>apart (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj eq)))
  have call : ∀ i,callAt i≠residentAt p := by intro i; cases i <;> nofun
  have before : ordinalInput (cleared s x) x.cursor x.stamp (residentAt p)=cleared s x (residentAt p) := by
    simp only [ordinalInput,CofinalMixedInstallBuffersCm.pairResult,CofinalMixedInstallBuffersCm.moved,write,
      ite_eq_right (by nofun : residentAt p≠pairAt .x),ite_eq_right (by nofun : residentAt p≠pairAt .out),
      ite_eq_right (by nofun : residentAt p≠packetAt)]
  exact (away _ _ _ _ outside).trans ((away _ _ _ _ (by nofun)).trans
    ((call_aside _ _ _ call).trans ((away _ _ _ _ (by nofun)).trans before)))

private theorem bootstrap_raw (s : Store Full Cell) (x : Input) (p : Tape)
    (view : withRadix s x (.inl p)=s (.inl p))
    (width : p≠CofinalWinningRecoveryBootCm.scalarWidth) (acc : p≠CofinalWinningRecoveryBootCm.scalarAcc)
    (modulus : p≠CofinalWinningRecoveryBootCm.scalarMod) (product : p≠CofinalWinningRecoveryBootCm.productMod)
    (rational : p≠CofinalWinningRecoveryBootCm.rationalMod)
    (row : p≠CofinalWinningRecoveryBootCm.rowsContext) (peel : p≠CofinalWinningRecoveryBootCm.peelContext)
    (pf : p≠CofinalWinningRecoveryBootCm.peelFlag) (pa : p≠CofinalWinningRecoveryBootCm.parityFlag)
    (rv : p≠CofinalWinningRecoveryBootCm.rationalView) (rvf : p≠CofinalWinningRecoveryBootCm.rationalViewFlag)
    (re : p≠CofinalWinningRecoveryBootCm.rationalEval) (ref : p≠CofinalWinningRecoveryBootCm.rationalEvalFlag)
    (qc : p≠CofinalWinningRecoveryBootCm.queryContext) (sh : p≠CofinalWinningRecoveryBootCm.sparseHeader) :
    cleared s x (.inl p)=s (.inl p) := by
  have atBoot := overlay_at bootLink (withContexts s x) (withScalar s x) (i:=.inl p) rfl
  have copy : cleared s x (.inl p)=withScalar s x (.inl p) :=
    (away (booted s x) packetAt (.inl p) [] (by nofun : (.inl p : Full)≠packetAt)).trans atBoot
  rw [copy]
  have dis (q : Tape) (neq : p≠q) : (.inl (.inl p) : CofinalWinningRecoveryBootCm.Full)≠publicAt q :=
    fun h=>neq (Sum.inl.inj (Sum.inl.inj h))
  simp only [withScalar,CofinalRecoveryBootExecCm.expose,CofinalRecoveryBootExecCm.constantState,
    CofinalRecoveryBootExecCm.marked,CofinalRecoveryBootExecCm.write,
    ite_eq_right (dis _ row),ite_eq_right (dis _ peel),ite_eq_right (dis _ pf),ite_eq_right (dis _ pa),
    ite_eq_right (dis _ rv),ite_eq_right (dis _ rvf),ite_eq_right (dis _ re),ite_eq_right (dis _ ref),
    ite_eq_right (dis _ qc),ite_eq_right (dis _ sh)]
  exact (CofinalMeasuredScalarBootExecCm.aside _ _ _ _ (dis _ width) (dis _ acc)
    (dis _ modulus) (dis _ product) (dis _ rational)).trans view

private theorem raw_end (s : Store Full Cell) (x : Input) (p : Tape)
    (except : ∀ q∈[CofinalPostNarrowRecipeSlotsCm.recipeContext,CofinalCRTResidentContextsCm.rationalHeader,
      CofinalWinningRecoveryBootCm.queryWidth,CofinalWinningRecoveryBootCm.queryZeros,CofinalWinningRecoveryBootCm.tableWidth,
      CofinalWinningRecoveryBootCm.regroupZeros,CofinalWinningRecoveryBootCm.scalarWidth,CofinalWinningRecoveryBootCm.scalarAcc,
      CofinalWinningRecoveryBootCm.scalarMod,CofinalWinningRecoveryBootCm.productMod,CofinalWinningRecoveryBootCm.rationalMod,
      CofinalWinningRecoveryBootCm.rowsContext,CofinalWinningRecoveryBootCm.peelContext,CofinalWinningRecoveryBootCm.peelFlag,
      CofinalWinningRecoveryBootCm.parityFlag,CofinalWinningRecoveryBootCm.rationalView,CofinalWinningRecoveryBootCm.rationalViewFlag,
      CofinalWinningRecoveryBootCm.rationalEval,CofinalWinningRecoveryBootCm.rationalEvalFlag,CofinalWinningRecoveryBootCm.queryContext,
      CofinalWinningRecoveryBootCm.sparseHeader],p≠q) : cleared s x (.inl p)=s (.inl p) := by
  apply bootstrap_raw s x p
  · apply CofinalMixedSourcesLiveCm.radix_raw_aside
    all_goals exact except _ (by simp)
  all_goals exact except _ (by simp)

private theorem cleared_call (s : Store Full Cell) (x : Input) (p : Pair.Port) (nonPacket : p≠.x) :
    cleared s x (callAt p)=state x.packet false p := by
  have preserved := artifact_aside s x (callAt p)
    (by
      cases p with
      | x => exact (nonPacket rfl).elim
      | _ => rintro ((i|i)|⟨⟩) <;> nofun)
    (by
      cases p with
      | x => exact (nonPacket rfl).elim
      | _ => rintro (i|⟨⟩) <;> nofun)
    (by
      cases p with
      | x => exact (nonPacket rfl).elim
      | _ => nofun)
  exact preserved.trans (call_exact _ _ p)

private theorem cleared_pair (s : Store Full Cell) (x : Input) (i : Packing.Once.Port) : cleared s x (pairAt i)=[] := by
  have p := artifact_aside s x (pairAt i) (by rintro ((p|p)|⟨⟩) <;> nofun)
    (by rintro (p|⟨⟩) <;> nofun) (by nofun)
  have q := call_aside (CofinalMixedInstallJunctionsCm.armed (bundled s x)) (state x.packet false) (pairAt i) (by intro p; cases p <;> nofun)
  have r := away (bundled s x) (callAt .second) (pairAt i) [Cell.bit true] (by nofun)
  have h := CofinalMixedInstallBuffersCm.family_stage_clear (booked s x) x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook
  exact p.trans (q.trans (r.trans (by cases i; exact h.1; exact h.2)))

private theorem book_scratch (m : Store Tape Cell) (fields : CofinalLiveFieldFamilyCm.Kind→Store CofinalLiveFieldFamilyCm.Family Cell)
    (x : Input) (p : CofinalPostNarrowArchiveCm.Resident) (ha : p≠.inr .archive)
    (hx : p≠.inl .x) (hf : p≠.inl .second) : booked (store m fields (fun _=>[])) x (residentAt p)=[] := by
  let s := store m fields (fun _=>[])
  rw [show booked s x (residentAt p)=CofinalPostNarrowProbeBooksCm.stored
      (fun q=>archived s x (residentAt q)) (tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook)) [.bit true] p
    from joined_exact _ _ (.inr p)]
  rcases p with (p|p)
  · cases p <;> first | exact (hx rfl).elim | exact (hf rfl).elim |
      exact joined_exact _ _ (.inr (.inl _))
  · cases p <;> first | exact (ha rfl).elim | exact joined_exact _ _ (.inr (.inr _))

structure EndLive (m : Store Tape Cell) (x : Input) : Prop where
  cursor : m CofinalWidePortsMountCm.mainCursor=tape x.cursor
  stamp : m CofinalWidePortsMountCm.stampAt=tape x.stamp
  parityFree : m CofinalPostNarrowRulesCm.mixedAt=[]

theorem end_layout (m : Store Tape Cell) (fields : CofinalLiveFieldFamilyCm.Kind→Store CofinalLiveFieldFamilyCm.Family Cell)
    (x : Input) (live : EndLive m x) : CofinalMixedInstallExecCm.EndLayout (store m fields (fun _=>[])) x := by
  let s := store m fields (fun _=>[])
  have old (p : CofinalPostNarrowArchiveCm.Resident) (ha : p≠.inr .archive) (hx : p≠.inl .x)
      (hf : p≠.inl .second) (hc : p≠.inr .counts) : cleared s x (residentAt p)=[] :=
    (resident_before s x p hc).trans ((measured_aside s x _ (by intro i; cases i <;> nofun) (by nofun) (by nofun)).trans
      (book_scratch m fields x p ha hx hf))
  refine ⟨?_,?_,cleared_pair s x .x,cleared_pair s x .out,cleared_call s x .arg (by nofun),
    cleared_call s x .first (by nofun),cleared_call s x .second (by nofun),?_,?_,?_⟩
  · refine (raw_end s x _ ?_).trans live.cursor
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
  · refine (raw_end s x _ ?_).trans live.stamp
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun
  · exact old _ (by nofun) (by nofun) (by nofun) (by nofun)
  · apply CofinalMixedInstallExecCm.resident_layout
    · exact (ordinals_aside s x _ (by nofun)).trans ((resident_before s x _ (by nofun)).trans (CofinalMixedSourcesLiveCm.measured_books s x))
    · exact (ordinals_aside s x _ (by nofun)).trans (old _ (by nofun) (by nofun) (by nofun) (by nofun))
    · exact (ordinals_aside s x _ (by nofun)).trans (old _ (by nofun) (by nofun) (by nofun) (by nofun))
    · exact (ordinals_aside s x _ (by nofun)).trans ((resident_before s x _ (by nofun)).trans
        ((measured_aside s x _ (by intro i; cases i <;> nofun) (by nofun) (by nofun)).trans
          (joined_exact _ _ (.inr (.inl .second)))))
    · exact (ordinals_aside s x _ (by nofun)).trans (resident_counts s x)
    · exact (ordinals_aside s x _ (by nofun)).trans ((resident_before s x _ (by nofun)).trans (CofinalMixedSourcesLiveCm.measured_archive s x))
    · exact ordinals_write s x
    · exact (ordinals_aside s x _ (by nofun)).trans (old _ (by nofun) (by nofun) (by nofun) (by nofun))
  · change ordinalResult (cleared s x) x.cursor x.stamp x.privateCount x.high (.inl CofinalPostNarrowRulesCm.mixedAt)=[]
    have noOrd : (.inl CofinalPostNarrowRulesCm.mixedAt : Full)≠residentAt (.inr .ordinals) := by nofun
    have noPacket : (.inl CofinalPostNarrowRulesCm.mixedAt : Full)≠packetAt := by nofun
    simp only [ordinalResult,CofinalMixedInstallBuffersCm.moved,CofinalMixedInstallBuffersCm.write,
      ite_eq_right noOrd,ite_eq_right noPacket]
    rw [call_aside _ _ _ (by intro p; cases p <;> nofun)]
    simp only [CofinalMixedInstallJunctionsCm.armed,ordinalInput,CofinalMixedInstallBuffersCm.pairResult,CofinalMixedInstallBuffersCm.moved,
      CofinalMixedInstallBuffersCm.write,ite_eq_right noPacket,
      ite_eq_right (by nofun : (.inl CofinalPostNarrowRulesCm.mixedAt : Full)≠pairAt .x),
      ite_eq_right (by nofun : (.inl CofinalPostNarrowRulesCm.mixedAt : Full)≠pairAt .out),
      ite_eq_right (by nofun : (.inl CofinalPostNarrowRulesCm.mixedAt : Full)≠callAt .second)]
    refine (raw_end s x _ ?_).trans live.parityFree
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> nofun

end CofinalMixedEndLiveCm

#print axioms CofinalMixedEndLiveCm.end_layout
