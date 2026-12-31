/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteMultiMixedExecCm
public import NarrowErasureInputsCm
public import CofinalNativeResumeCm
public import Batteries.Tactic.OpenPrivate
import all NarrowErasureInputsCm
import all NarrowWideFactorMountCm
public import CofinalWinningMixedDriverCm
import all CofinalNativeResumeCm
import all ReachedNarrowDriverCm

@[expose] public section

/-! Explicit algebraic work bounds for the Stage-4 post-Narrow mixed and
resume blocks, together with their arithmetic rate bounds. -/

noncomputable section
namespace Wave3GConcreteMixedWorkBoundsCm

open BitTape BitTape.Packing BitXCode BitYBackend
open ExpandedRadixRecoveryCm (overlay_at drawSub)
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open private narrowFirst narrowLater narrowFirstMiss narrowLaterMiss
  copyFirst copyLater copyFirstMiss copyLaterMiss copyWide at_dst elsewhere
  from NarrowErasureInputsCm
open NarrowWideFactorMountCm (base recover)
open private tail from NarrowWideFactorMountCm
open CofinalWinningMixedDriverCm (resume)

set_option autoImplicit false
set_option maxRecDepth 40500
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 178000

/-! ### Part 1: explicit work expression for the wide-first mixed block -/

def mirrorWorkBound (source : Store Tape Cell) : ℕ :=
  3 * (source CofinalPostNarrowRulesCm.wideSource).length + 4

def mixedWorkBound (work : ℕ) : ℕ := 2 * work + 2

def wideFirstMixedWorkBound (source : Store Tape Cell) (firstWork work : ℕ) : ℕ :=
  (firstWork + 1 + mirrorWorkBound source) + 1 + mixedWorkBound work

theorem wide_first_mixed_exec_le {N : ℕ} {m source : Store Tape Cell}
    {firstWork : ℕ}
    (first : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec m source firstWork)
    (wideFree : source CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : Snapshot N (Wave3GConcreteMultiMixedExecCm.mirrored source))
    (sized : SurveyFit snap limit)
    (ma : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .main)
    (wi : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .wide)
    (na : FieldTrace N (Wave3GConcreteMultiMixedExecCm.mirrored source) .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (work : ℕ), ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store (Wave3GConcreteMultiMixedExecCm.mirrored source)
        (readyFields ma wi na a b c) (fun _ => [])
      let out := installed fields u
      ∃ paid : ℕ, paid ≤ wideFirstMixedWorkBound source firstWork work ∧
        CofinalWideFirstMixedCm.mixed.Exec m (fun p => out (.inl p)) paid := by
  obtain ⟨a, b, c, cp, work, ac, bc, ran⟩ :=
    Wave3GConcreteMultiMixedExecCm.wide_first_mixed_exec
      first wideFree big limit snap sized ma wi na
  exact ⟨a, b, c, cp, work, ac, bc, wideFirstMixedWorkBound source firstWork work, le_rfl, ran⟩

theorem wideFirstMixedWorkBound_rate (source : Store Tape Cell) (firstWork work B : ℕ)
    (hfirst : firstWork ≤ B) (hwork : work ≤ B) :
    wideFirstMixedWorkBound source firstWork work ≤
      (B + 1 + mirrorWorkBound source) + 1 + (2 * B + 2) := by
  unfold wideFirstMixedWorkBound mixedWorkBound
  omega

/-! ### Part 2: exact copy-work expression for `NarrowErasureInputsCm` and `CofinalNativeResumeCm` -/

local instance {W : Type} : DecidableEq (NarrowErasureInputsCm.Tape W) := Classical.decEq _

def copyWorkBound {W : Type} (p : W) (b : Store (NarrowErasureInputsCm.Tape W) Cell) : ℕ :=
  ((((3 * (b (.inl NarrowTwoPassCommitCm.firstKeys)).length + 4) + 1 +
     (3 * (b (.inl NarrowTwoPassCommitCm.laterKeys)).length + 4)) + 1 +
     (3 * (b (.inl NarrowTwoPassCommitCm.firstMiss)).length + 4)) + 1 +
     (3 * (b (.inl NarrowTwoPassCommitCm.laterMiss)).length + 4)) + 1 +
     (3 * (b (.inr (.inl p))).length + 4)

theorem narrow_erasure_copy_exact {W : Type} (p : W)
    (m : Store (NarrowErasureInputsCm.Tape W) Cell)
    (first : m NarrowErasureInputsCm.firstLog = [])
    (later : m NarrowErasureInputsCm.laterLog = [])
    (small : m NarrowErasureInputsCm.firstLatch = [])
    (large : m NarrowErasureInputsCm.laterLatch = [])
    (wide : m NarrowErasureInputsCm.wideLog = []) :
    (NarrowErasureInputsCm.block p).Exec m (NarrowErasureInputsCm.installed m p)
      (copyWorkBound p m) := by
  let m₁ := NarrowErasureInputsCm.write m NarrowErasureInputsCm.firstLog (m narrowFirst)
  let m₂ := NarrowErasureInputsCm.write m₁ NarrowErasureInputsCm.laterLog (m narrowLater)
  let m₃ := NarrowErasureInputsCm.write m₂ NarrowErasureInputsCm.firstLatch (m narrowFirstMiss)
  let m₄ := NarrowErasureInputsCm.write m₃ NarrowErasureInputsCm.laterLatch (m narrowLaterMiss)
  have a : (copyFirst : Block (NarrowErasureInputsCm.Tape W)).Exec m m₁
      (3 * (m narrowFirst).length + 4) :=
    Block.copy_exec _ _ _ rfl first (at_dst _ _ _) (fun _ h => (elsewhere _ _ h).symm)
  have b1 : (copyLater : Block (NarrowErasureInputsCm.Tape W)).Exec m₁ m₂
      (3 * (m narrowLater).length + 4) :=
    Block.copy_exec _ _ _ (elsewhere _ _ (by nofun)) ((elsewhere _ _ (by nofun)).trans later)
      (at_dst _ _ _) (fun _ h => (elsewhere _ _ h).symm)
  have c : (copyFirstMiss : Block (NarrowErasureInputsCm.Tape W)).Exec m₂ m₃
      (3 * (m narrowFirstMiss).length + 4) :=
    Block.copy_exec _ _ _
      (by simp [m₂, m₁, NarrowErasureInputsCm.write, NarrowErasureInputsCm.firstLog,
            NarrowErasureInputsCm.laterLog, narrowFirstMiss])
      (by calc
        m₂ NarrowErasureInputsCm.firstLatch = m₁ NarrowErasureInputsCm.firstLatch :=
          elsewhere _ _ (by nofun)
        _ = m NarrowErasureInputsCm.firstLatch := elsewhere _ _ (by nofun)
        _ = [] := small)
      (at_dst _ _ _) (fun _ h => (elsewhere _ _ h).symm)
  have d : (copyLaterMiss : Block (NarrowErasureInputsCm.Tape W)).Exec m₃ m₄
      (3 * (m narrowLaterMiss).length + 4) :=
    Block.copy_exec _ _ _
      (by simp [m₃, m₂, m₁, NarrowErasureInputsCm.write, NarrowErasureInputsCm.firstLog,
            NarrowErasureInputsCm.laterLog, NarrowErasureInputsCm.firstLatch, narrowLaterMiss])
      (by calc
        m₃ NarrowErasureInputsCm.laterLatch = m₂ NarrowErasureInputsCm.laterLatch :=
          elsewhere _ _ (by nofun)
        _ = m₁ NarrowErasureInputsCm.laterLatch := elsewhere _ _ (by nofun)
        _ = m NarrowErasureInputsCm.laterLatch := elsewhere _ _ (by nofun)
        _ = [] := large)
      (at_dst _ _ _) (fun _ h => (elsewhere _ _ h).symm)
  have e : (copyWide p).Exec m₄ (NarrowErasureInputsCm.installed m p)
      (3 * (m (.inr (.inl p))).length + 4) :=
    Block.copy_exec _ _ _
      (by simp [m₄, m₃, m₂, m₁, NarrowErasureInputsCm.write, NarrowErasureInputsCm.firstLog,
            NarrowErasureInputsCm.laterLog, NarrowErasureInputsCm.firstLatch,
            NarrowErasureInputsCm.laterLatch])
      (by calc
        m₄ NarrowErasureInputsCm.wideLog = m₃ NarrowErasureInputsCm.wideLog :=
          elsewhere _ _ (by nofun)
        _ = m₂ NarrowErasureInputsCm.wideLog := elsewhere _ _ (by nofun)
        _ = m₁ NarrowErasureInputsCm.wideLog := elsewhere _ _ (by nofun)
        _ = m NarrowErasureInputsCm.wideLog := elsewhere _ _ (by nofun)
        _ = [] := wide)
      (at_dst _ _ _) (fun _ h => (elsewhere _ _ h).symm)
  exact (((a.seq b1).seq c).seq d).seq e

theorem native_resume_returned_exact {m : Store Tape Cell} {b : Store NarrowWideFactorMountCm.Base Cell}
    {scratch : Store Walk.Port Cell}
    {out : Store ReachedBandPrivateDriverCm.Tape Cell} {used : List Bool} {work N : ℕ}
    {answer : Option ℕ}
    (before : CofinalNativeResumeCm.view m = NarrowWideFactorMountCm.bank b scratch)
    (first : b NarrowErasureInputsCm.firstLog = [])
    (later : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wide : b NarrowErasureInputsCm.wideLog = [])
    (ran : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort))
      out used work)
    (compact : ∀ p, out (ReachedBandPrivateDriverCm.compactAt p) = Compact.output N answer p) :
    let done := CofinalNativeResumeCm.installed m
      (CofinalNativeResumeCm.tailOut (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort)
        scratch out)
    resume.Exec m done used (copyWorkBound WideReachedMainErasureCm.certPort b + 1 + work) ∧
      ∀ p, done (.inl p) = Compact.output N answer p := by
  intro done
  let ready := NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort
  have copied := narrow_erasure_copy_exact WideReachedMainErasureCm.certPort b
    first later firstMiss laterMiss wide
  have collect := base.subrun copied (m := NarrowWideFactorMountCm.bank b scratch)
    (s := NarrowWideFactorMountCm.bank ready scratch) (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | i) off
      · cases (off.symm.trans (base.forward i (.inl i) rfl))
      · rfl)
  have finish := drawSub tail NarrowWideFactorMountCm.tailAt (fun _ => rfl)
    (m := NarrowWideFactorMountCm.bank ready scratch) ran (fun _ => rfl)
  have tailRan : recover.Exec (CofinalNativeResumeCm.view m)
      (CofinalNativeResumeCm.tailOut ready scratch out) used
      (copyWorkBound WideReachedMainErasureCm.certPort b + 1 + work) := by
    rw [before]
    simpa only [recover, CofinalNativeResumeCm.tailOut, List.nil_append] using
      collect.draw.seq finish
  refine ⟨CofinalNativeResumeCm.mounted tailRan, ?_⟩
  intro p
  exact (CofinalNativeResumeCm.installed_compact m _ p).trans
    ((overlay_at tail (NarrowWideFactorMountCm.bank ready scratch) out
      (show tail.toSlot (ReachedBandPrivateDriverCm.compactAt p) =
        some (NarrowWideFactorMountCm.compactAt p) from rfl)).trans (compact p))

theorem copyWorkBound_rate {W : Type} (p : W)
    (b : Store (NarrowErasureInputsCm.Tape W) Cell) (B : ℕ)
    (h1 : (b (.inl NarrowTwoPassCommitCm.firstKeys)).length ≤ B)
    (h2 : (b (.inl NarrowTwoPassCommitCm.laterKeys)).length ≤ B)
    (h3 : (b (.inl NarrowTwoPassCommitCm.firstMiss)).length ≤ B)
    (h4 : (b (.inl NarrowTwoPassCommitCm.laterMiss)).length ≤ B)
    (h5 : (b (.inr (.inl p))).length ≤ B) :
    copyWorkBound p b ≤ 15 * B + 24 := by
  unfold copyWorkBound
  omega

end Wave3GConcreteMixedWorkBoundsCm

#print axioms Wave3GConcreteMixedWorkBoundsCm.wide_first_mixed_exec_le
#print axioms Wave3GConcreteMixedWorkBoundsCm.wideFirstMixedWorkBound_rate
#print axioms Wave3GConcreteMixedWorkBoundsCm.narrow_erasure_copy_exact
#print axioms Wave3GConcreteMixedWorkBoundsCm.native_resume_returned_exact
#print axioms Wave3GConcreteMixedWorkBoundsCm.copyWorkBound_rate
