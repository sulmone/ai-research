/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildSampleAgreementCm
public import MainMarkedFloorReaderSeedCm
public import FreshSeedMountCm
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliaryPoolSupport
import all MainReachedSetupColumnsCm

@[expose] public section

/-! The reached numeric basis supplies one setting on every raw
coefficient sample. Only a row of the native field guard emits
a setting. The physical accessor emits that same setting. -/
noncomputable section
namespace CofinalMainTotalSampleSettingCm

open Finset BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open BitYBaseCalls (Coefficients initBody initCost fee)
open BitYSetup.Field (baseForm Strong)
open BitYSetup.Field.Guard (read)
open RoughInitializedSetupPacket (Accepted)
open MainParentChildIncidences (tapeForm)
open MainMarkedFloorReaderSeedCm (Matches)
open CofinalMainChildDeletionMomentCm (SampleAgreement)
open CofinalMainChildSampleAgreementCm (nativeSeed sample)
open FifthIncoming (envSize)
open Wave3GPrivateTenMainInputs (fieldHeight degree law sigma sigma_pos)
open OriginalFiniteCoefficientLaw (vectors)
open private vectorSupport from LateAuxiliaryPoolSupport
open private listed_of_complete from MainReachedSetupColumnsCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 9100000

structure Basis (N n Q r : ℕ) where
  middle : T
  final : T
  head : T
  first : Call head (num Q) middle 1
  second : Call middle (num r) final (initCost N n Q r)
  read : ∀ i,Call final (num i.val) (integer (baseForm N n Q r i)) (fee N n Q r+60)

def basis {N n : ℕ} {built : T} (good : Coefficients N n built) (Q r : ℕ) : Basis N n Q r :=
  let calls := (FreshSeedMountCm.callbacks good Q r).2
  let more := Classical.choose_spec calls
  let spec := Classical.choose_spec more
  ⟨Classical.choose calls,Classical.choose more,
    .pair (.lam initBody) (FreshSeedMountCm.config n built),spec.1,spec.2.1,spec.2.2⟩

def coefficientWidth (xs : List (Option ℤ)) : ℕ :=
  (Finset.range xs.length).sup (fun i => (BitYSetup.Field.Guard.read xs i).natAbs.size)

theorem coefficient_fits (xs : List (Option ℤ)) (i : ℕ) :
    (BitYSetup.Field.Guard.read xs i).natAbs.size ≤ coefficientWidth xs := by
  by_cases live : i<xs.length
  · exact Finset.le_sup (f:=fun j => (BitYSetup.Field.Guard.read xs j).natAbs.size) (mem_range.mpr live)
  · unfold BitYSetup.Field.Guard.read
    simp [List.getElem?_eq_none (Nat.le_of_not_gt live)]

def fieldWidth {n : ℕ} (leaf : Accepted n) : ℕ :=
  (univ : Finset (Fin (n+2+1))).sup (fun i => (leaf.field i).natAbs.size)

def width {n : ℕ} (leaf : Accepted n) : ℕ := max (coefficientWidth leaf.coefficients) (fieldWidth leaf)

def work (N n Q r : ℕ) := max (fee N n Q r+60) (BitYProbeCount.access (n+3)+20)

def native {N k n : ℕ} {built : T} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (good : Coefficients N n built) (numeric probes : T) (leaf : Accepted n) : Setting k N :=
  let C := basis good leaf.Q leaf.r
  MainSettledSettingCm.setting rh grh
    (MainSettledSettingCm.source N leaf C.final (work N n leaf.Q leaf.r) (width leaf)
      (fun i => (C.read i).mono (le_max_left _ _))
      (fun i => (coefficient_fits leaf.coefficients i).trans (le_max_left _ _)))
    (MainSettledSettingCm.discriminant N leaf) numeric probes

def leafFor (N n Q r : ℕ) (xs : List (Option ℤ)) : Accepted n :=
  ⟨Q,r,xs,tapeForm Q r (baseForm N n Q r) xs⟩

def total {N k n : ℕ} {built : T} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (good : Coefficients N n built) (numeric probes : T) (z : PhysicalRootedLaw.Tape) : Setting k N :=
  native rh grh good numeric probes (leafFor N n z.1.1 z.1.2 z.2)

def recover {N k n : ℕ} [NeZero N] {built : T} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (good : Coefficients N n built) (numeric probes : T) (Q r : ℕ) (xs : List (Option ℤ)) :
    Option (Setting k N) :=
  match PhysicalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | .row _ => some (total rh grh good numeric probes (sample Q r xs))
  | _ => none

theorem total_matches {N k n : ℕ} {built : T} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (good : Coefficients N n built) (odd : Odd N) (fit : 4 ≤ fieldHeight N)
    (numeric probes : T) (z : PhysicalRootedLaw.Tape) :
    Matches (nativeSeed N n odd fit).base.form z (total (k:=k) rh grh good numeric probes z) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem emitted {N k n : ℕ} [NeZero N] {built : T}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (good : Coefficients N n built)
    (numeric probes : T) (z : PhysicalRootedLaw.Tape) {a : Setting k N}
    (got : recover rh grh good numeric probes z.1.1 z.1.2 z.2=some a) :
    a=total rh grh good numeric probes z ∧
      ∃ leaf,SharedRootDrawCm.result (N:=N) (baseForm N n) z.1.1 z.1.2 z.2=.row leaf := by
  unfold recover at got
  cases step : PhysicalFieldSetup.run (N:=N) z.1.1 z.1.2 (baseForm N n z.1.1 z.1.2) z.2 with
  | failed => simp [step] at got
  | factor d proper => simp [step] at got
  | row F =>
    simp only [step,Option.some.injEq] at got
    refine ⟨?_,⟨⟨z.1.1,z.1.2,z.2,F⟩,?_⟩⟩
    · cases z
      exact got.symm
    · simp only [SharedRootDrawCm.result,RoughInitializedSetupPacket.finish,step]

theorem supported {N k n : ℕ} [NeZero N] {built : T}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (good : Coefficients N n built)
    (odd : Odd N) (fit : 4 ≤ fieldHeight N) (numeric probes : T) (B : ℚ) (deg : n+2=degree N)
    (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
    (z : PhysicalRootedLaw.Tape) (mem : z∈(law N B large env).support) {a : Setting k N}
    (got : recover rh grh good numeric probes z.1.1 z.1.2 z.2=some a) :
    SampleAgreement a (nativeSeed N n odd fit).base.form z := by
  obtain ⟨rfl,leaf,row⟩ := emitted rh grh good numeric probes z got
  have word : z.2∈(vectors (sigma N B) N.size (sigma_pos B large)
      ((by decide : 0<64).trans_le large) (n+2)).support := by
    rw [deg]
    change z∈(PhysicalUnmarkedLaw.rational (fieldHeight N) env).support.sigma (fun _ =>
      (vectors (sigma N B) N.size (sigma_pos B large)
        ((by decide : 0<64).trans_le large) (degree N)).support) at mem
    exact (mem_sigma.mp mem).2
  have len := (vectorSupport (sigma_pos B large) ((by decide : 0<64).trans_le large) (n+2) word).1
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at row
  have complete : none∉z.2 := by
    cases guard : PhysicalFieldSetup.run (N:=N) z.1.1 z.1.2 (baseForm N n z.1.1 z.1.2) z.2 with
    | failed => simp [guard] at row
    | factor d proper => simp [guard] at row
    | row F => exact (PhysicalFieldSetup.returned _ _ _ _ F guard).complete
  exact ⟨rfl,rfl,rfl,rfl,rfl,listed_of_complete len complete⟩

theorem literal {N k n Q r : ℕ} [NeZero N] {built selected : T}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (good : Coefficients N n built)
    (numeric probes : T) (xs : List (Option ℤ)) (F : FieldIncidences.Form (n+2))
    (guard : PhysicalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs=.row F)
    (observed : Strong n ⟨Q,r,xs,F⟩ selected) :
    let a : Setting k N := total rh grh good numeric probes (sample Q r xs)
    let b := basis good Q r
    Call MainSettledSettingCm.program
      (MainSettledSettingCm.readerInput N n k b.head selected probes numeric) (.pair a.key (.bit true))
      (MainSettledSettingCm.fee N n k 1 (initCost N n Q r) (work N n Q r) (width (leafFor N n Q r xs))) := by
  intro a b
  have field := (PhysicalFieldSetup.returned _ _ _ _ F guard).coefficients
  let leaf := leafFor N n Q r xs
  have strong : Strong n leaf selected := by
    rw [field] at observed
    exact observed
  have fieldFit (i : Fin (n+2+1)) : (leaf.field i).natAbs.size ≤ width leaf :=
    (Finset.le_sup (s:=univ) (f:=fun j => (leaf.field j).natAbs.size) (mem_univ i)).trans (le_max_right _ _)
  exact MainSettledSettingCm.counted rh grh numeric probes strong b.first b.second
    (fun i => (b.read i).mono (le_max_left _ _))
    (fun i => (coefficient_fits leaf.coefficients i).trans (le_max_left _ _)) fieldFit (le_max_right _ _)


private theorem descend_key_irrelevant {N k : ℕ} (c : RetimedMainCallbackCm.Plan N) (a : Setting k N) (key : T) :
    ∀ (h j q : ℕ) (s : ZMod q),
      MainHybridReaderCm.descend c ({a with key := key} : Setting k N) h j q s =
        MainHybridReaderCm.descend c a h j q s := by
  intro h
  induction h with
  | zero => intro j q s; rfl
  | succ h ih =>
    intro j q s
    rw [MainHybridReaderCm.descend_step, MainHybridReaderCm.descend_step]
    have hbr : MainHybridReaderCm.branch c ({a with key := key} : Setting k N) true h (j+1) =
        MainHybridReaderCm.branch c a true h (j+1) := by
      funext p u
      unfold MainHybridReaderCm.branch
      simp only [ih]
    have hlater : c.later ({a with key := key} : Setting k N) q s h (j+1) = c.later a q s h (j+1) := rfl
    have hcomp : RetimedMainFloorOrdinaryCm.completed c ({a with key := key} : Setting k N) s h (j+1) =
        RetimedMainFloorOrdinaryCm.completed c a s h (j+1) := rfl
    have honce : ∀ r, ({a with key := key} : Setting k N).once true r = a.once true r := fun _ => rfl
    simp only [ih, hbr, hlater, hcomp, honce]

theorem inner_key_irrelevant {N k : ℕ} (c : RetimedMainCallbackCm.Plan N) (a : Setting k N) (key : T) :
    ∀ (h j q : ℕ) (s : ZMod q),
      MainHybridFairReaderCm.inner c ({a with key := key} : Setting k N) h j q s =
        MainHybridFairReaderCm.inner c a h j q s := by
  intro h
  induction h with
  | zero => intro j q s; rfl
  | succ h ih =>
    intro j q s
    have terminal : RetimedMainFloorOrdinaryCm.completed c ({a with key := key} : Setting k N) s h (j+1) =
        RetimedMainFloorOrdinaryCm.completed c a s h (j+1) := rfl
    have request : MainHybridReaderCm.withChild (c.later ({a with key := key} : Setting k N) q s h (j+1))
        (MainHybridReaderCm.branch c ({a with key := key} : Setting k N) true h (j+1)) =
        MainHybridReaderCm.withChild (c.later a q s h (j+1)) (MainHybridReaderCm.branch c a true h (j+1)) := by
      congr 1
      funext p u
      unfold MainHybridReaderCm.branch
      simp only [descend_key_irrelevant]
    simp only [MainHybridFairReaderCm.inner,terminal,request,ih]

theorem inner_packet_irrelevant {N k n : ℕ} {built : T}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (good : Coefficients N n built)
    (numeric probes numeric' probes' : T) (z : PhysicalRootedLaw.Tape)
    (c : RetimedMainCallbackCm.Plan N) (h j q : ℕ) (s : ZMod q) :
    MainHybridFairReaderCm.inner c (total (k:=k) rh grh good numeric' probes' z) h j q s =
      MainHybridFairReaderCm.inner c (total (k:=k) rh grh good numeric probes z) h j q s := by
  let a := total (k:=k) rh grh good numeric probes z
  let b := total (k:=k) rh grh good numeric' probes' z
  change MainHybridFairReaderCm.inner c {a with key := b.key} h j q s =
      MainHybridFairReaderCm.inner c a h j q s
  exact inner_key_irrelevant c a b.key h j q s

end CofinalMainTotalSampleSettingCm

#print axioms CofinalMainTotalSampleSettingCm.total_matches
#print axioms CofinalMainTotalSampleSettingCm.supported
#print axioms CofinalMainTotalSampleSettingCm.literal
#print axioms CofinalMainTotalSampleSettingCm.inner_packet_irrelevant
