/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainPoolAdmissionCm
public import CofinalRetimedFieldMissCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainPoolLawCm
import all CofinalLastAcceptedFieldLawCm

@[expose] public section

/-! Price the lack of a selected field on the actual address and
coefficient word. Every slot at the same checked address is paid. -/
noncomputable section
namespace CofinalMainPoolMissCm

open BitTape Real Filter IntegerInputScales
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open FreshAuxPaidPoolCm (pool)
open CofinalMainPoolLawCm (selectReader selected accepts)
open CofinalMainPoolAdmissionCm (field)
open Wave3GPrivateTenMainInputs (fieldHeight)
open CofinalIdealWinningFloorCm (Word readEvent read_mass)
open PrivateVirtualUniform (prob)
open private keep selected_eq from CofinalMainPoolLawCm
open private no_hit from CofinalLastAcceptedFieldLawCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

private theorem slot_miss {N n σ Q r fields : ℕ} [NeZero N]
    (live : (1/2:ℝ) ≤ accepts N n σ Q r) :
    (pool (RetimedMainNoiseSlotCm.reader σ N n Q r) fields).mean
      (fun xs=>if selected xs=none then (1:ℝ) else 0)≤(1/2:ℝ)^fields := by
  let slot := RetimedMainNoiseSlotCm.reader σ N n Q r
  let q := slot.mean (fun x=>if keep x=none then (1:ℝ) else 0)
  have q0 : 0 ≤ q := by
    calc
      0 = slot.mean (fun _=>(0:ℝ)) := (Reader.mean_const slot 0).symm
      _ ≤ _ := RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun x _=>by split <;> norm_num)
  have total : accepts N n σ Q r+q=1 := by
    unfold accepts q
    rw [←Reader.mean_add]
    calc
      _ = slot.mean (fun _=>(1:ℝ)) := by
        apply congrArg slot.mean
        funext x
        by_cases yes : keep x=none <;> simp [yes]
      _ = _ := Reader.mean_const slot 1
  rw [show (fun xs=>if selected xs=none then (1:ℝ) else 0)=
      (fun xs=>if CofinalLastAcceptedFieldLawCm.last keep xs=none then (1:ℝ) else 0) from by
        funext xs; rw [selected_eq]]
  rw [no_hit]
  exact pow_le_pow_left₀ q0 (by linarith only [total,live]) fields

theorem measured (N n σ fields : ℕ) [NeZero N]
    (available : ∀ Q r,RoughFieldProbeComposition.Reached (FreshAddressTapeCm.reader N (fieldHeight N))
      (.row (Q,r)) → (1/2:ℝ) ≤ accepts N n σ Q r) :
    (selectReader N n σ fields).mean (fun out=>if out=none then (1:ℝ) else 0)≤
      (CofinalRetimedFieldLawCm.reader N (fieldHeight N) n σ).mean (fun out=>if out=none then (1:ℝ) else 0)+
      (1/2:ℝ)^fields := by
  let address := FreshAddressTapeCm.reader N (fieldHeight N)
  rw [selectReader,CofinalRetimedFieldLawCm.reader,Reader.mean_bind,Reader.mean_bind]
  rw [←Reader.mean_const address ((1/2:ℝ)^fields),←Reader.mean_add]
  apply RoughFieldProbeComposition.mean_mono_reached
  intro out found
  cases out with
  | failed => exact le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ)≤1/2) _)
  | factor _ _ => exact le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ)≤1/2) _)
  | row address =>
    obtain ⟨Q,r⟩ := address
    rw [Reader.mean_bind,Reader.mean_bind]
    simp only [Reader.mean,Option.some_ne_none,ite_false,Reader.mean_const,zero_add]
    exact slot_miss (available Q r found)

theorem finite (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],∀ (n fields fuel : ℕ) (B : ℚ) (large : 64 ≤ N.size),
      let σ := RetimedMainExactSetupCm.sigma N B
      (field N n fields B).depth ≤ fuel →
      (CofinalRetimedFieldLawCm.reader N (fieldHeight N) n σ).depth ≤ fuel →
      (∀ Q r,RoughFieldProbeComposition.Reached (FreshAddressTapeCm.reader N (fieldHeight N))
        (.row (Q,r)) → (1/2:ℝ) ≤ accepts N n σ Q r) →
      prob (fun w : Word fuel=>readEvent (field N n fields B) (fun row=>row=none) (List.ofFn w))≤
        2*exp (-(K*H N))+(1/2:ℝ)^fields := by
  filter_upwards [CofinalRetimedFieldMissCm.finite_main rh
    (Link1AcceptedClosure.production_character_grh grh) K] with N addressBound
  intro nz n fields fuel B large σ poolFits singleFits available
  obtain ⟨_,checked⟩ := addressBound
  have base := checked n fuel B large singleFits
  rw [read_mass _ _ fuel singleFits] at base
  have ind : (fun a : Option CofinalRetimedFieldLawCm.Raw => PrivateVirtualUniform.indicator (a = none)) =
      (fun a : Option CofinalRetimedFieldLawCm.Raw => if a = none then (1 : ℝ) else 0) := by
    funext a
    by_cases h : a = none <;> simp [PrivateVirtualUniform.indicator,h]
  rw [ind] at base
  rw [read_mass _ _ fuel poolFits,ind]
  exact (measured N n σ fields available).trans (add_le_add base (le_refl _))

end CofinalMainPoolMissCm

#print axioms CofinalMainPoolMissCm.measured
#print axioms CofinalMainPoolMissCm.finite
