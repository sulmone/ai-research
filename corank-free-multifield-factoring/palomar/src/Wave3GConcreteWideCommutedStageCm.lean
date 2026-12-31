/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteReaderFubiniCm
public import Wave3GSetupLossCm
public import Wave3GConcretePhaseChronologyCm
public import CofinalWideFirstErasureRelativeCm
public import CofinalWideFirstErasureCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteWideCommutedStageCm

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

open FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator prob)
open CofinalIdealWinningFloorCm (readEvent Seeded)
open RelaxedDispatchCm (Mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CappedPrivateDescendantDemandCm (Record)
open CofinalWideFirstErasureCm (Leaf charged admittedFailure)
open CofinalWideFirstErasureRelativeCm (stage)
open scoped Classical

/-! ### 1. The post-`pfx` Wide step -/

def wideAfter {N : ℕ}
    (good : Prop) [Decidable good]
    (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ)
    (next : Mount N →
      List (Outcome N Word) →
      FairStoppedSuffix.Reader Leaf)
    (wOpt : Option (Mount N)) : FairStoppedSuffix.Reader Bool :=
  if good then
    match wOpt with
    | none => .done false
    | some c =>
        (CofinalWideFirstErasureCm.charged c main occurrence ordinal lower top hi want
          (WideMainDemandCm.primes top hi main) (next c)).bind fun p => .done (decide p)
  else
    .done false

/-! ### 2. The chronological commuted Wide step -/

def commutedWideStep {N : ℕ} {μ : Type}
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : FairStoppedSuffix.Reader μ)
    (good : μ → Prop)
    (mainOf : μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : μ → Mount N →
      List (Outcome N Word) →
      FairStoppedSuffix.Reader Leaf) :
    FairStoppedSuffix.Reader Bool :=
  letI := Classical.propDecidable
  widePool.bind fun wOpt =>
    midStep.bind fun m =>
      wideAfter (good m) (mainOf m) occurrence ordinal lower top
        (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns) (nextLeaf m) wOpt

/-! ### 3. Mean of `wideAfter` equals the relative stage mean -/

theorem wideAfter_mean_eq_stage {N : ℕ}
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ)
    (next : Mount N → List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (good : Prop) [Decidable good] (hgood : good) :
    widePool.mean (fun wOpt =>
      (wideAfter good main occurrence ordinal lower top hi want next wOpt).mean
        (fun b => indicator (b = true))) =
    (stage widePool main occurrence ordinal lower top hi want
      (WideMainDemandCm.primes top hi main) next).mean indicator := by
  unfold stage
  rw [Reader.mean_bind]
  congr 1
  funext wOpt
  unfold wideAfter
  rw [ite_eq_left hgood]
  cases wOpt with
  | none =>
    simp [Reader.mean, indicator]
  | some c =>
    rw [Reader.mean_bind]
    congr 1
    funext p
    by_cases hp : p
    · simp [Reader.mean, indicator, hp]
    · simp [Reader.mean, indicator, hp]

theorem wideAfter_mean_eq_zero {N : ℕ}
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ)
    (next : Mount N → List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (good : Prop) [Decidable good] (hgood : ¬ good) :
    widePool.mean (fun wOpt =>
      (wideAfter good main occurrence ordinal lower top hi want next wOpt).mean
        (fun b => indicator (b = true))) = 0 := by
  have hconst : (fun wOpt : Option (Mount N) =>
      (wideAfter good main occurrence ordinal lower top hi want next wOpt).mean
        (fun b => indicator (b = true))) = fun _ => (0 : ℝ) := by
    funext wOpt
    unfold wideAfter
    rw [ite_eq_right hgood]
    simp [Reader.mean, indicator]
  rw [hconst]
  exact Wave3GConcreteReaderFubiniCm.mean_const widePool 0

/-! ### 4. Commuted Wide step mean bound -/

theorem commutedWideStep_mean_le {N : ℕ} {μ : Type}
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : FairStoppedSuffix.Reader μ)
    (good : μ → Prop)
    (mainOf : μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : μ → Mount N →
      List (Outcome N Word) →
      FairStoppedSuffix.Reader Leaf)
    (hpaid : ∀ m : μ, good m →
      (stage widePool (mainOf m) occurrence ordinal lower top
        (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns)
        (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) (mainOf m))
        (nextLeaf m)).mean indicator ≤ (1 / 20 : ℝ)) :
    (commutedWideStep widePool midStep good mainOf occurrence ordinal lower top columns
      nextLeaf).mean (fun b => indicator (b = true)) ≤ (1 / 20 : ℝ) := by
  classical
  unfold commutedWideStep
  rw [Reader.mean_bind]
  simp_rw [Reader.mean_bind]
  rw [Wave3GConcreteReaderFubiniCm.reader_mean_comm]
  have hinner : ∀ m : μ,
      widePool.mean (fun wOpt =>
        (wideAfter (good m) (mainOf m) occurrence ordinal lower top
          (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns)
          (nextLeaf m) wOpt).mean (fun b => indicator (b = true))) ≤ (1 / 20 : ℝ) := by
    intro m
    by_cases hg : good m
    · rw [wideAfter_mean_eq_stage widePool (mainOf m) occurrence ordinal lower top
        (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns) (nextLeaf m)
        (good m) hg]
      exact hpaid m hg
    · rw [wideAfter_mean_eq_zero widePool (mainOf m) occurrence ordinal lower top
        (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns) (nextLeaf m)
        (good m) hg]
      norm_num
  have hle : midStep.mean (fun m =>
      widePool.mean (fun wOpt =>
        (wideAfter (good m) (mainOf m) occurrence ordinal lower top
          (FifthOwnRationalPopulation.rationalCutoff N) (32 * columns)
          (nextLeaf m) wOpt).mean (fun b => indicator (b = true)))) ≤
      midStep.mean (fun _ => (1 / 20 : ℝ)) :=
    Wave3GConcreteReaderFubiniCm.mean_mono midStep hinner
  rw [Wave3GConcreteReaderFubiniCm.mean_const] at hle
  exact hle

/-! ### 5. Seeded commuted Wide bound -/

def commutedWideBad {E : Type} {raw fuel : ℕ} {N : ℕ} {μ : Type}
    (pfx : E × (Fin raw → E) → FairStoppedSuffix.Reader μ)
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : E × (Fin raw → E) → μ → FairStoppedSuffix.Reader μ)
    (good : E × (Fin raw → E) → μ → μ → Prop)
    (mainOf : E × (Fin raw → E) → μ → μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : E × (Fin raw → E) → μ → μ → Mount N →
      List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (admitA : E × (Fin raw → E) → μ → Prop)
    (x : Seeded E raw fuel) : Prop :=
  readEvent
    ((pfx (x.1, x.2.1)).bind fun a =>
      (commutedWideStep widePool (midStep (x.1, x.2.1) a) (good (x.1, x.2.1) a)
        (mainOf (x.1, x.2.1) a) occurrence ordinal lower top columns
        (nextLeaf (x.1, x.2.1) a)).bind fun b =>
        .done (admitA (x.1, x.2.1) a ∧ (b = true)))
    (fun p => p) (List.ofFn x.2.2)

theorem commuted_wide_seeded_bound {E : Type} [Fintype E] [Nonempty E]
    {raw fuel : ℕ} {N : ℕ} {μ : Type}
    (pfx : E × (Fin raw → E) → FairStoppedSuffix.Reader μ)
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : E × (Fin raw → E) → μ → FairStoppedSuffix.Reader μ)
    (good : E × (Fin raw → E) → μ → μ → Prop)
    (mainOf : E × (Fin raw → E) → μ → μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : E × (Fin raw → E) → μ → μ → Mount N →
      List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (admitA : E × (Fin raw → E) → μ → Prop)
    (admit : Seeded E raw fuel → Prop)
    (beforeFits : ∀ y, (pfx y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((pfx y).bind fun a =>
        (commutedWideStep widePool (midStep y a) (good y a) (mainOf y a)
          occurrence ordinal lower top columns (nextLeaf y a)).bind fun b =>
          .done (admitA y a ∧ (b = true))).depth ≤ fuel)
    (admitCover : ∀ x : Seeded E raw fuel,
      readEvent (pfx (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) → admit x)
    (paid : ∀ y a, admitA y a →
      (commutedWideStep widePool (midStep y a) (good y a) (mainOf y a)
        occurrence ordinal lower top columns (nextLeaf y a)).mean
        (fun b => indicator (b = true)) ≤ (1 / 20 : ℝ)) :
    prob (fun x => admit x ∧
      commutedWideBad pfx widePool midStep good mainOf occurrence ordinal lower top columns
        nextLeaf admitA x) ≤
      (1 / 20 : ℝ) * prob admit := by
  have hprice : (0 : ℝ) ≤ 1 / 20 := by norm_num
  refine Wave3GSetupLossCm.conditional_stage_seeded
    (before := pfx)
    (step := fun y a =>
      commutedWideStep widePool (midStep y a) (good y a) (mainOf y a)
        occurrence ordinal lower top columns (nextLeaf y a))
    (admitA := admitA)
    (badB := fun _ _ b => b = true)
    (admit := admit)
    (stageFault := fun x =>
      commutedWideBad pfx widePool midStep good mainOf occurrence ordinal lower top columns
        nextLeaf admitA x)
    (price := 1 / 20) hprice beforeFits combinedFits admitCover ?_ paid
  intro x hx hfault
  exact hfault

/-! ### 6. Deterministic unpacking of a non-bad commuted Wide run -/

theorem not_commutedWideBad_unpack {E : Type} {raw fuel : ℕ} {N : ℕ} {μ : Type}
    (pfx : E × (Fin raw → E) → FairStoppedSuffix.Reader μ)
    (widePool : FairStoppedSuffix.Reader (Option (Mount N)))
    (midStep : E × (Fin raw → E) → μ → FairStoppedSuffix.Reader μ)
    (good : E × (Fin raw → E) → μ → μ → Prop)
    (mainOf : E × (Fin raw → E) → μ → μ → List (Record N))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : E × (Fin raw → E) → μ → μ → Mount N →
      List (Outcome N Word) → FairStoppedSuffix.Reader Leaf)
    (admitA : E × (Fin raw → E) → μ → Prop)
    (x : Seeded E raw fuel)
    (hnotbad : ¬ commutedWideBad pfx widePool midStep good mainOf occurrence ordinal lower top
      columns nextLeaf admitA x)
    (a : μ) (mid1 : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitA (x.1, x.2.1) a)
    (c : Mount N) (mid2 : List Bool)
    (hwide : widePool.read mid1 = some (some c, mid2))
    (m : μ) (mid3 : List Bool)
    (hmid : (midStep (x.1, x.2.1) a).read mid2 = some (m, mid3))
    (hgood : good (x.1, x.2.1) a m)
    (outs : List (Outcome N Word)) (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a m))).read mid3 = some (outs, mid4))
    (leaf : Leaf) (rem : List Bool)
    (hnext : (nextLeaf (x.1, x.2.1) a m c outs).read mid4 = some (leaf, rem)) :
    ¬ CofinalWideFirstErasureCm.admittedFailure (mainOf (x.1, x.2.1) a m)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a m))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff N)
      (32 * columns) outs leaf := by
  classical
  intro hfail
  apply hnotbad
  unfold commutedWideBad
  unfold readEvent
  refine ⟨admitA (x.1, x.2.1) a ∧ (true = true), rem, ?_, ⟨hadmitA, rfl⟩⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨a, mid1, hpfx, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨true, rem, ?_, rfl⟩
  unfold commutedWideStep
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨some c, mid2, hwide, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨m, mid3, hmid, ?_⟩
  unfold wideAfter
  rw [ite_eq_left hgood]
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨admittedFailure (mainOf (x.1, x.2.1) a m)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N)
        (mainOf (x.1, x.2.1) a m))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff N)
      (32 * columns) outs leaf, rem, ?_, by simp [Reader.read, decide_eq_true hfail]⟩
  unfold CofinalWideFirstErasureCm.charged
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨outs, mid4, hqueue, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨leaf, rem, hnext, rfl⟩

end Wave3GConcreteWideCommutedStageCm

#print axioms Wave3GConcreteWideCommutedStageCm.wideAfter
#print axioms Wave3GConcreteWideCommutedStageCm.commutedWideStep
#print axioms Wave3GConcreteWideCommutedStageCm.wideAfter_mean_eq_stage
#print axioms Wave3GConcreteWideCommutedStageCm.wideAfter_mean_eq_zero
#print axioms Wave3GConcreteWideCommutedStageCm.commutedWideStep_mean_le
#print axioms Wave3GConcreteWideCommutedStageCm.commutedWideBad
#print axioms Wave3GConcreteWideCommutedStageCm.commuted_wide_seeded_bound
#print axioms Wave3GConcreteWideCommutedStageCm.not_commutedWideBad_unpack
