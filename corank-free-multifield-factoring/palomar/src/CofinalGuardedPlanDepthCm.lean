/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedIdealFloorCm
public import CofinalIdealPrivatePrefixCm
public import CofinalPublicWinningTailCm

@[expose] public section

/-! A quota guard truncates the fixed reader. -/
noncomputable section
namespace CofinalGuardedPlanDepthCm

open BitTape Finset
open FairStoppedSuffix FairStoppedSuffix.Reader
open AdaptiveClassDraw (Plan)
open ReachedPrivatePlanAgreement (fixed)
open CofinalQuotaGuardPlanCm (guarded charge)
open CofinalGuardedIdealFloorCm (priced original)
open CofinalPrivateHistoryPlanCm (History empty)
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenCenteredVisit (raw)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7600000

theorem fixed_depth {E K : Type} (mark : K→E→Prop) (cap used : K→ℕ)
    {n : ℕ} (plan : Plan E n) (data : Fin n→E) :
    (fixed (guarded mark cap plan used) data).depth≤(fixed plan data).depth := by
  induction plan generalizing used with
  | stop => exact le_rfl
  | flip left right il ir =>
    simp only [guarded,fixed,Reader.depth]
    exact Nat.succ_le_succ (max_le_max (il used data) (ir used data))
  | ask next ih =>
    by_cases room : ∀ i,charge mark used (data 0) i≤cap i
    · simp only [guarded,fixed,ite_eq_left room]
      exact ih (data 0) (charge mark used (data 0)) (fun j=>data j.succ)
    · simp only [guarded,fixed,ite_eq_right room,Reader.depth]
      exact Nat.zero_le _

theorem bind_depth {A B : Type} (r : Reader A) (f : A→Reader B) (bound : ℕ)
    (fit : ∀ a,(f a).depth≤bound) :
    (r.bind f).depth≤r.depth+bound := by
  induction r with
  | done a => simpa only [Reader.bind,Reader.depth,Nat.zero_add] using fit a
  | draw left right il ir =>
    simp only [Reader.bind,Reader.depth]
    omega

theorem public_depth (C : CofinalPublicWinningTailCm.Checked)
    (land : CofinalPublicWinningTailCm.Landing C) (budget : ℕ) :
    (CofinalPublicWinningTailCm.finish C land budget).depth≤budget := by
  let scan := bounded (ReachedPublicBlockReaderCm.instruction C.raw.rule C.raw.done)
    budget (land.pc,land.store)
  let flag (out : Option (Store (CofinalPublicWinningTailCm.Full C) Cell)) : Reader (Option Bool) :=
    Reader.done (out.map (fun s=>CofinalPublicWinningTailCm.factorFlag (fun i=>s (.inl i))))
  let unwrap (out : Option Bool) : Reader Bool := Reader.done (out.getD false)
  have scanFit : scan.depth≤budget := bounded_depth _ _ _
  have flagFit : (scan.bind flag).depth ≤ scan.depth := by
    simpa only [Nat.add_zero] using bind_depth scan flag 0 (fun _=>Nat.zero_le _)
  have endFit : ((scan.bind flag).bind unwrap).depth ≤ (scan.bind flag).depth := by
    simpa only [Nat.add_zero] using bind_depth (scan.bind flag) unwrap 0 (fun _=>Nat.zero_le _)
  exact endFit.trans (flagFit.trans scanFit)

theorem plan_depth {u v : ℕ} [Fact (2<u)] [Fact (2<v)] (B ζ : ℚ)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (before budget : ℕ)
    (finish : Reduced (u*v)→History→Reader Bool)
    (screens : ∀ seed (draws : Fin (raw (u*v) B ζ)→Reduced (u*v)),
      (CofinalIdealPrivatePrefixCm.screens rh grh seed draws empty).depth≤before)
    (publicFits : ∀ seed history,(finish seed history).depth≤budget)
    (seed : Reduced (u*v)) (draws : Fin (raw (u*v) B ζ)→Reduced (u*v)) :
    (fixed (priced (u:=u) (v:=v) B ζ rh grh finish seed) draws).depth≤before+budget := by
  have guarded := fixed_depth (CofinalBoundedPrivatePlanCm.mark (u:=u) (v:=v) seed)
    (Wave3GPrivateTenCenteredVisit.capVisits (u*v) B ζ) (fun _=>0)
    (original (u:=u) (v:=v) B ζ rh grh finish seed) draws
  apply guarded.trans
  unfold original
  rw [CofinalIdealPrivatePrefixCm.fixed_body]
  apply (bind_depth _ _ budget (fun result=>by
    cases result with
    | early flag => exact Nat.zero_le budget
    | complete history => exact publicFits seed history)).trans
  exact Nat.add_le_add_right (screens seed draws) budget

end CofinalGuardedPlanDepthCm

#print axioms CofinalGuardedPlanDepthCm.fixed_depth
#print axioms CofinalGuardedPlanDepthCm.public_depth
#print axioms CofinalGuardedPlanDepthCm.plan_depth
