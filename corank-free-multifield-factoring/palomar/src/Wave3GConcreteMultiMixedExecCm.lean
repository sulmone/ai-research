/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstMixedCm
public import CofinalNativeMixedReachedCm
public import CofinalPostNarrowMultiRulesCm
public import CofinalPostNarrowRecipeSlotsCm
public import CofinalWinningMixedCm
public import CofinalMixedCoreLiveCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Compose the reached multi-rule compiler, the grouped recipe-slot
producer, the wide mirror, and the mixed initializer into the exact
`CofinalWideFirstMixedCm.mixed` block, exposing explicit work bounds. -/

noncomputable section
namespace Wave3GConcreteMultiMixedExecCm

open BitTape BitXCode
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open CofinalWidePortsMountCm (write mainCursor)
open CofinalPostNarrowRulesCm (narrowAt maskReceipt historyReceipt)
open CofinalPostNarrowRecipeSlotsCm (recipeSource recipeTokens)
open ReachedNarrowMultiRuleFramesCm (Multi certificates rules)

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- The reached multi-rule compiler followed by the grouped recipe-slot
producer. -/
abbrev multiRulesAndRecipes : BitTape.Block CofinalWinningDriverCm.Tape :=
  CofinalPostNarrowMultiRulesCm.block.seq CofinalPostNarrowRecipeSlotsCm.block

/-- Definitional equality with the wide-first mixed block. -/
theorem multiRulesAndRecipes_mixed_eq :
    ((multiRulesAndRecipes.seq CofinalPostNarrowRulesCm.mirrorWide).seq
      CofinalWinningMixedCm.block) = CofinalWideFirstMixedCm.mixed := by rfl

/-- The copied Main store used by the multi-rule compiler. -/
def copiedMain (m : Store Tape Cell) :=
  write m maskReceipt (m historyReceipt)

/-- The formatted rule store produced by the multi-rule compiler directly on `m`
(`mirrorMain` already ran before `narrow` in `CofinalWideFirstMixedCm`). -/
def formatted (m : Store Tape Cell) (base : ℕ) (first later : List Multi) :=
  write m narrowAt
    (OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later)))

/-- The numbered recipe store produced by the recipe-slot producer. -/
def numbered (m : Store Tape Cell) (base : ℕ) (first later : List Multi) (fields : ℕ) :=
  write (formatted m base first later) recipeSource (recipeTokens fields)

/-- The wide mirror store. -/
def mirrored (m : Store Tape Cell) :=
  write m CofinalPostNarrowRulesCm.wideAt (m CofinalPostNarrowRulesCm.wideSource)

/-- Explicit work bound for the multi-rule compiler and recipe-slot
producer, in terms of the archive width `room`, the number of rules,
and the number of accepted fields. -/
def preWorkBound (room : ℕ) (ruleCount fields : ℕ) : ℕ :=
  (room + 1) * (ruleCount + 1) + 3 * (fields + 1) + 2 * fields + 16

/-- Compose the reached multi-rule compiler and the grouped recipe-slot
producer on `mScan2`, with an explicit work bound. -/
theorem multi_rules_and_recipes_exec {N n : ℕ} (m : Store Tape Cell)
    (lo hi base room : ℕ) (key : T) (first later : List Multi)
    {outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {rows : List T}
    (cursor : m mainCursor =
      TreeIO.tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : CofinalPostNarrowRulesCm.bandView m
        PrivateSeededPairedBandsCm.firstKeyPort = (certificates first).reverse)
    (laterRead : CofinalPostNarrowRulesCm.bandView m
        PrivateSeededPairedBandsCm.laterKeyPort = (certificates later).reverse)
    (fitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (first++later))
    (rulesFree : m narrowAt = [])
    (accepted : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong n)) outs rows)
    (archiveRead : formatted m base first later CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (recipeFree : formatted m base first later recipeSource = [])
    (widths : ∀ r ∈ rows, TreeIO.width (NarrowAcceptedOrdinalCm.raw r) ≤ room)
    (fitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric room j) :
    ∃ work, multiRulesAndRecipes.Exec m
        (numbered m base first later (AcceptedFieldArchiveCm.accepted outs).length) work := by
  obtain ⟨w₁, formattedRules⟩ := CofinalPostNarrowMultiRulesCm.reached m
    N lo hi base room key first later cursor firstRead laterRead fitRules rulesFree
  obtain ⟨w₂, recipe⟩ := CofinalPostNarrowRecipeSlotsCm.reached (formatted m base first later)
    room accepted archiveRead recipeFree widths fitSlots
  refine ⟨w₁ + 1 + w₂, ?_⟩
  exact formattedRules.seq recipe

/-- The visible mixed initializer, with explicit work bound. -/
theorem visible {N : ℕ} {m : Store Tape Cell} (big : 1 < N) (limit : ℕ)
    (snap : Snapshot N m) (sized : SurveyFit snap limit)
    (ma : FieldTrace N m .main) (wi : FieldTrace N m .wide) (na : FieldTrace N m .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store m (readyFields ma wi na a b c) (fun _ => [])
      let out := installed fields u
      CofinalWinningMixedCm.block.Exec m (fun p => out (.inl p)) (2 * work + 2) := by
  obtain ⟨a, b, c, cp, work, ac, bc, ran⟩ :=
    CofinalMixedCoreLiveCm.install_exec big limit snap sized ma wi na
  refine ⟨a, b, c, cp, work, ac, bc, ?_⟩
  exact (CofinalWinningMixedCm.reached (room := work) ran (fun _ => rfl) (fun p => by
    have h := ran.length (.inr p)
    change _ ≤ 0 + work at h
    simpa only [Nat.zero_add] using h)).mono (by omega)

/-- Explicit work bound for the wide mirror. -/
def mirrorWorkBound (source : Store Tape Cell) : ℕ :=
  3 * (source CofinalPostNarrowRulesCm.wideSource).length + 4

/-- Explicit work bound for the mixed initializer. -/
def mixedWorkBound (work : ℕ) : ℕ := 2 * work + 2

/-- Compose the multi-rule compiler, recipe-slot producer, wide mirror,
and mixed initializer into the exact `CofinalWideFirstMixedCm.mixed`
block, with an explicit work bound. -/
theorem wide_first_mixed_exec {N : ℕ} {m source : Store Tape Cell}
    {firstWork : ℕ}
    (first : multiRulesAndRecipes.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : Snapshot N (mirrored source)) (sized : SurveyFit snap limit)
    (ma : FieldTrace N (mirrored source) .main)
    (wi : FieldTrace N (mirrored source) .wide)
    (na : FieldTrace N (mirrored source) .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store (mirrored source)
        (readyFields ma wi na a b c) (fun _ => [])
      let out := installed fields u
      CofinalWideFirstMixedCm.mixed.Exec m (fun p => out (.inl p))
        ((firstWork + 1 + mirrorWorkBound source) + 1 + mixedWorkBound work) := by
  have copy := CofinalPostNarrowRulesCm.wide_mirrored source wideFree
  obtain ⟨a, b, c, cp, work, ac, bc, run⟩ := visible big limit snap sized ma wi na
  refine ⟨a, b, c, cp, work, ac, bc, ?_⟩
  rw [← multiRulesAndRecipes_mixed_eq]
  exact (first.seq copy).seq run

/-- The full work bound for the wide-first mixed execution. -/
def wideFirstMixedWorkBound (source : Store Tape Cell) (firstWork work : ℕ) : ℕ :=
  (firstWork + 1 + mirrorWorkBound source) + 1 + mixedWorkBound work

/-- The wide-first mixed execution with the explicit work bound exposed. -/
theorem wide_first_mixed_exec_bounded {N : ℕ} {m source : Store Tape Cell}
    {firstWork : ℕ}
    (first : multiRulesAndRecipes.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : Snapshot N (mirrored source)) (sized : SurveyFit snap limit)
    (ma : FieldTrace N (mirrored source) .main)
    (wi : FieldTrace N (mirrored source) .wide)
    (na : FieldTrace N (mirrored source) .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store (mirrored source)
        (readyFields ma wi na a b c) (fun _ => [])
      let out := installed fields u
      CofinalWideFirstMixedCm.mixed.Exec m (fun p => out (.inl p))
        (wideFirstMixedWorkBound source firstWork work) ∧
      wideFirstMixedWorkBound source firstWork work =
        (firstWork + 1 + mirrorWorkBound source) + 1 + mixedWorkBound work := by
  obtain ⟨a, b, c, cp, work, ac, bc, ran⟩ :=
    wide_first_mixed_exec first wideFree big limit snap sized ma wi na
  exact ⟨a, b, c, cp, work, ac, bc, ran, rfl⟩

end Wave3GConcreteMultiMixedExecCm

#print axioms Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes_mixed_eq
#print axioms Wave3GConcreteMultiMixedExecCm.multi_rules_and_recipes_exec
#print axioms Wave3GConcreteMultiMixedExecCm.visible
#print axioms Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec
#print axioms Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec_bounded
