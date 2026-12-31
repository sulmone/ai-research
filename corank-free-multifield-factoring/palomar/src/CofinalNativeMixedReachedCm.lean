/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedCoreLiveCm
public import CofinalWideFirstMixedCm
public import CofinalWinningMixedDriverCm

@[expose] public section

/-! Replay the reached rule compiler, grouped recipe-slot producer,
wide mirror, and mixed initializer in the native recovery branch. -/

noncomputable section
namespace CofinalNativeMixedReachedCm

open BitTape BitXCode
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open CofinalWidePortsMountCm (write mainCursor)
open CofinalPostNarrowRulesCm (narrowAt maskReceipt historyReceipt)
open CofinalPostNarrowRecipeSlotsCm (recipeSource recipeTokens)
open ReachedNarrowPairRuleFramesCm (Pair certificates rules)

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

def copiedMain (m : Store Tape Cell) :=
  write m maskReceipt (m historyReceipt)

def formatted (m : Store Tape Cell) (base : ℕ) (first later : List Pair) :=
  write (copiedMain m) narrowAt
    (OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later)))

def numbered (m : Store Tape Cell) (base : ℕ) (first later : List Pair) (fields : ℕ) :=
  write (formatted m base first later) recipeSource (recipeTokens fields)

def mirrored (m : Store Tape Cell) :=
  write m CofinalPostNarrowRulesCm.wideAt (m CofinalPostNarrowRulesCm.wideSource)

theorem rules_and_recipes {N n : ℕ} (m : Store Tape Cell) (lo hi base room : ℕ) (key : T)
    (first later : List Pair) {outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {rows : List T}
    (maskFree : m maskReceipt=[])
    (cursor : copiedMain m mainCursor=TreeIO.tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : CofinalPostNarrowRulesCm.bandView (copiedMain m) PrivateSeededPairedBandsCm.firstKeyPort=
      (certificates first).reverse)
    (laterRead : CofinalPostNarrowRulesCm.bandView (copiedMain m) PrivateSeededPairedBandsCm.laterKeyPort=
      (certificates later).reverse)
    (fitRules : ReachedNarrowPairRuleFramesCm.Fits room base (first++later))
    (rulesFree : copiedMain m narrowAt=[])
    (accepted : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong n)) outs rows)
    (archiveRead : formatted m base first later CofinalPostNarrowRecipeSlotsCm.groupedArchive=
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (recipeFree : formatted m base first later recipeSource=[])
    (widths : ∀ r∈rows,TreeIO.width (NarrowAcceptedOrdinalCm.raw r)≤room)
    (fitSlots : ∀ j,1≤j → j≤1+(AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric room j) :
    ∃ work, ((CofinalPostNarrowRulesCm.mirrorMain.seq CofinalPostNarrowRulesCm.block).seq
        CofinalPostNarrowRecipeSlotsCm.block).Exec m
      (numbered m base first later (AcceptedFieldArchiveCm.accepted outs).length) work := by
  have main := CofinalPostNarrowRulesCm.main_mirrored m maskFree
  obtain ⟨_,formattedRules⟩ := CofinalPostNarrowRulesCm.reached (copiedMain m)
    N lo hi base room key first later cursor firstRead laterRead fitRules rulesFree
  obtain ⟨_,recipe⟩ := CofinalPostNarrowRecipeSlotsCm.reached (formatted m base first later)
    room accepted archiveRead recipeFree widths fitSlots
  exact ⟨_,(main.seq formattedRules).seq recipe⟩

/-- Scratch starts empty. A stack gains at most one cell per tick, so
the real install bill already pays the following erasure. -/
theorem visible {N : ℕ} {m : Store Tape Cell} (big : 1<N) (limit : ℕ)
    (snap : Snapshot N m) (sized : SurveyFit snap limit)
    (ma : FieldTrace N m .main) (wi : FieldTrace N m .wide) (na : FieldTrace N m .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store m (readyFields ma wi na a b c) (fun _=>[])
      let out := installed fields u
      CofinalWinningMixedCm.block.Exec m (fun p=>out (.inl p)) (2*work+2) := by
  obtain ⟨a,b,c,cp,work,ac,bc,ran⟩ := CofinalMixedCoreLiveCm.install_exec big limit snap sized ma wi na
  refine ⟨a,b,c,cp,work,ac,bc,?_⟩
  exact (CofinalWinningMixedCm.reached (room:=work) ran (fun _=>rfl) (fun p=>by
    have h := ran.length (.inr p)
    change _≤0+work at h
    simpa only [Nat.zero_add] using h)).mono (by omega)

theorem mixed {N : ℕ} {m source : Store Tape Cell} {P : Block Tape} {firstWork : ℕ}
    (first : P.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt=[]) (big : 1<N) (limit : ℕ)
    (snap : Snapshot N (mirrored source)) (sized : SurveyFit snap limit)
    (ma : FieldTrace N (mirrored source) .main) (wi : FieldTrace N (mirrored source) .wide)
    (na : FieldTrace N (mirrored source) .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store (mirrored source) (readyFields ma wi na a b c) (fun _=>[])
      let out := installed fields u
      ((P.seq CofinalPostNarrowRulesCm.mirrorWide).seq CofinalWinningMixedCm.block).Exec m (fun p=>out (.inl p))
        ((firstWork+1+(3*(source CofinalPostNarrowRulesCm.wideSource).length+4))+1+(2*work+2)) := by
  have copy := CofinalPostNarrowRulesCm.wide_mirrored source wideFree
  obtain ⟨a,b,c,cp,work,ac,bc,run⟩ := visible big limit snap sized ma wi na
  exact ⟨a,b,c,cp,work,ac,bc,(first.seq copy).seq run⟩

end CofinalNativeMixedReachedCm

#print axioms CofinalNativeMixedReachedCm.rules_and_recipes
#print axioms CofinalNativeMixedReachedCm.visible
#print axioms CofinalNativeMixedReachedCm.mixed
