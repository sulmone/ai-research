/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrepareReceiptsCm
public import PairedPrivateOrdinalMountCm
public import ReachedNarrowPairRuleFramesCm
public import Batteries.Tactic.OpenPrivate
public import PairedSubstitutionPeelCm
import all PairedSubstitutionPeelCm

public section

/-! The actual first and later narrow certificates feed a single linear
rule compiler. Its base is the reached Main cursor, and its output is
already on the private expansion worker's narrow rule tape. -/
noncomputable section
namespace CofinalPostNarrowRulesCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalPrepareReceiptsCm (Tape Producer recoveryAt)
open CofinalWidePortsMountCm (mainCursor write)
open PairedSubstitutionPeelCm (Band compiled bank)
open PairedPrivateOrdinalMountCm (countSource)
open ReachedNarrowPairRuleFramesCm (Pair certificates rules)
open private compilerLink copyReceipt flush copied pushed from PairedSubstitutionPeelCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 175000

abbrev Native := PairedSubstitutionPeelCm.Port
abbrev Full := Tape ⊕ Native

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _

@[expose] def producerAt (p : Producer) : Tape := recoveryAt (.inr (.inr (PrivateMixedDriverTailCm.liveAt (.inl p))))
@[expose] def workerAt (p : MixedMainFrameCallbackCm.Work) : Tape := producerAt (.inr (.inl (.inr (.inl p))))
@[expose] def narrowAt : Tape := workerAt (.inr ())
@[expose] def wideAt : Tape := workerAt (.inl (.inl (.inl (.inr (.inr false)))))
@[expose] def mixedAt : Tape := workerAt (.inl MixedPeeledFrameCm.residentPort)

@[expose] def wideSource : Tape :=
  .inr (.inr (.inr (.inl (NarrowWideFactorMountCm.wideAt WideReachedMainErasureCm.rulesPort))))

@[expose] def historyReceipt : Tape := .inr CofinalMainReceiptMountCm.historyAt

@[expose] def maskReceipt : Tape := recoveryAt (.inl (.inl HistoryDemandLiveInputCm.mainLedger))

@[expose] def bandAt (p : Band) : Tape :=
  if p=countSource then mainCursor else CofinalHistoryJobsMountCm.historyAt (.inl p)

private theorem band_injective : Function.Injective bandAt := by
  intro i j h
  by_cases hi : i=countSource <;> by_cases hj : j=countSource
  · exact hi.trans hj.symm
  · have bad : mainCursor=CofinalHistoryJobsMountCm.historyAt (.inl j) := by simpa only [bandAt,hi,hj,ite_true,ite_false] using h
    cases bad
  · have bad : CofinalHistoryJobsMountCm.historyAt (.inl i)=mainCursor := by simpa only [bandAt,hi,hj,ite_true,ite_false] using h
    cases bad
  · have same : CofinalHistoryJobsMountCm.historyAt (.inl i)=CofinalHistoryJobsMountCm.historyAt (.inl j) := by
      simpa only [bandAt,hi,hj,ite_false] using h
    exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj same))))

private theorem band_apart (p : Band) : bandAt p≠narrowAt := by
  unfold bandAt
  split <;> intro h <;> cases h

private def port : Native→Full
  | .inl p=>.inl (bandAt p)
  | .inr (.inl .src)=>.inl narrowAt
  | p=>.inr p

private def wired := injection port (by
  rintro (i|(i|i)) (j|(j|j)) h
  · exact congrArg Sum.inl (band_injective (Sum.inl.inj h))
  · cases j <;> first | exact (band_apart i (Sum.inl.inj h)).elim | cases h
  · cases h
  · cases i <;> first | exact (band_apart j (Sum.inl.inj h).symm).elim | cases h
  · cases i <;> cases j <;> cases h <;> rfl
  · cases i <;> cases h
  · cases h
  · cases j <;> cases h
  · cases h; rfl)

private def gather := (((copyReceipt PrivateSeededPairedBandsCm.laterKeyPort).seq flush).seq
  ((copyReceipt PrivateSeededPairedBandsCm.firstKeyPort).seq flush))
private def compiler := (PairedPrivateOrdinalMountCm.load.seq gather).seq
  (compilerLink.subcall ReachedNarrowPairRuleFramesCm.block)
private def counterAt : Full := .inr (.inr (.inl .ctx))
private def clear := Block.clear counterAt

def block : Block Tape := BitTape.Mod.Mount.hide ((wired.subcall compiler).seq clear)

@[expose] def bandView (m : Store Tape Cell) : Store Band Cell := fun p=>m (bandAt p)

theorem reads (m : Store Tape Cell) :
    bandView m countSource=m mainCursor ∧
    bandView m PrivateSeededPairedBandsCm.firstKeyPort=
      m (CofinalHistoryJobsMountCm.historyAt (.inl PrivateSeededPairedBandsCm.firstKeyPort)) ∧
    bandView m PrivateSeededPairedBandsCm.laterKeyPort=
      m (CofinalHistoryJobsMountCm.historyAt (.inl PrivateSeededPairedBandsCm.laterKeyPort)) := by
  have first : PrivateSeededPairedBandsCm.firstKeyPort ≠ countSource := by
    intro eq
    cases eq
  have later : PrivateSeededPairedBandsCm.laterKeyPort ≠ countSource := by
    intro eq
    cases eq
  refine ⟨?_,?_,?_⟩
  · simp only [bandView,bandAt,ite_true]
  · simp only [bandView,bandAt,ite_eq_right first]
  · simp only [bandView,bandAt,ite_eq_right later]

private theorem cert_append (first later : List Pair) :
    certificates (first++later)=certificates first++certificates later := by
  simp [certificates,PrivateCompletionDictionaryCm.frames,batch,List.flatMap_append]

private theorem compile_reached (b : Store Band Cell) (N lo hi base room : ℕ) (key : T)
    (first later : List Pair) (cursor : b countSource=tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : b PrivateSeededPairedBandsCm.firstKeyPort=(certificates first).reverse)
    (laterRead : b PrivateSeededPairedBandsCm.laterKeyPort=(certificates later).reverse)
    (fits : ReachedNarrowPairRuleFramesCm.Fits room base (first++later)) :
    let fs := OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later))
    ∃ work,compiler.Exec (bank b (Walk.bank [] [] [] [] []) (fun _=>[]) [])
      (bank b (Walk.place fs (num (base+2*(first++later).length)) []) (fun _=>[]) []) work := by
  intro fs
  let scratch : Store Walk.Port Cell := fun _=>[]
  have start := PairedPrivateOrdinalMountCm.loaded b scratch N lo hi key base cursor
  have a := copied b scratch PrivateSeededPairedBandsCm.laterKeyPort base [] (certificates later) laterRead
  have c := pushed b scratch base [] (certificates later)
  have d := copied b scratch PrivateSeededPairedBandsCm.firstKeyPort base (certificates later++[])
    (certificates first) firstRead
  have e := pushed b scratch base (certificates later++[]) (certificates first)
  have ran := ReachedNarrowPairRuleFramesCm.format (first++later) fits
  rw [cert_append,←List.append_nil (certificates later)] at ran
  have emit := compilerLink.subrun ran
    (m:=bank b (Walk.place (certificates first++(certificates later++[])) (num base) []) scratch [])
    (s:=bank b (Walk.place fs (num (base+2*(first++later).length)) []) scratch [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|(p|⟨⟩))) off
      · rfl
      · cases off
      · cases p <;> rfl
      · rfl)
  exact ⟨_,(start.seq ((a.seq c).seq (d.seq e))).seq emit⟩

theorem reached (m : Store Tape Cell) (N lo hi base room : ℕ) (key : T)
    (first later : List Pair) (cursor : m mainCursor=tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : bandView m PrivateSeededPairedBandsCm.firstKeyPort=(certificates first).reverse)
    (laterRead : bandView m PrivateSeededPairedBandsCm.laterKeyPort=(certificates later).reverse)
    (fits : ReachedNarrowPairRuleFramesCm.Fits room base (first++later)) (blank : m narrowAt=[]) :
    let fs := OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later))
    ∃ work,block.Exec m (write m narrowAt fs) work := by
  intro fs
  let b := bandView m
  let value := tape (num (base+2*(first++later).length))
  let updated := write m narrowAt fs
  let intermediate : Store Full Cell := fun p=>if p=counterAt then value else Block.fill Native updated p
  obtain ⟨_,ran⟩ := compile_reached b N lo hi base room key first later ((reads m).1.trans cursor) firstRead laterRead fits
  have mounted := wired.subrun ran (m:=Block.fill Native m) (s:=intermediate) (by
    rintro (p|(p|p))
    · rfl
    · cases p <;> first | rfl | exact blank.symm
    · rcases p with (q|⟨⟩)
      · cases q <;> rfl
      · rfl) (by
    rintro (p|(p|p))
    · change m (bandAt p)=intermediate (.inl (bandAt p))
      rw [show intermediate (.inl (bandAt p))=updated (bandAt p) from ite_eq_right (by nofun)]
      exact (ite_eq_right (band_apart p)).symm
    · cases p <;> first
      | exact (ite_eq_left rfl).symm
      | exact (ite_eq_right (by nofun)).symm
      | exact ((ite_eq_right (by nofun : (.inl narrowAt : Full)≠counterAt)).trans
          (ite_eq_left rfl)).symm
    · rcases p with (_|⟨⟩) <;> exact (ite_eq_right (by nofun)).symm) (by
    rintro (p|p) off
    · have apart : p≠narrowAt := by
        intro eq
        subst p
        cases (off.symm.trans (wired.forward compiled (.inl narrowAt) rfl))
      exact ((ite_eq_right (by nofun : (.inl p : Full)≠counterAt)).trans (ite_eq_right apart)).symm
    · have apart : (.inr p : Full)≠counterAt := by
        intro eq
        have same : p=(.inr (.inl .ctx) : Native) := Sum.inr.inj eq
        subst p
        cases (off.symm.trans (wired.forward (.inr (.inl .ctx)) counterAt rfl))
      exact (ite_eq_right apart).symm)
  have done : clear.Exec intermediate (Block.fill Native updated) (value.length+2) :=
    Block.clear_exec _ (ite_eq_left rfl) rfl (fun _ h=>ite_eq_right h)
  exact ⟨_,BitTape.Mod.Mount.hide_exec (mounted.seq done)⟩

@[expose] def mirrorWide := Block.copy wideSource wideAt (by nofun)
@[expose] def mirrorMain := Block.copy historyReceipt maskReceipt (by nofun)

theorem wide_mirrored (m : Store Tape Cell) (free : m wideAt=[]) :
    mirrorWide.Exec m (write m wideAt (m wideSource)) (3*(m wideSource).length+4) :=
  Block.copy_exec _ _ _ rfl free (ite_eq_left rfl) (fun _ h=>(ite_eq_right h).symm)

theorem main_mirrored (m : Store Tape Cell) (free : m maskReceipt=[]) :
    mirrorMain.Exec m (write m maskReceipt (m historyReceipt)) (3*(m historyReceipt).length+4) :=
  Block.copy_exec _ _ _ rfl free (ite_eq_left rfl) (fun _ h=>(ite_eq_right h).symm)

end CofinalPostNarrowRulesCm

#print axioms CofinalPostNarrowRulesCm.reached
#print axioms CofinalPostNarrowRulesCm.wide_mirrored
#print axioms CofinalPostNarrowRulesCm.main_mirrored
