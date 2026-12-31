/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedSuffixDebitCm
public import WideReachedSourceLossCm

@[expose] public section

/-! Combine the same-field marked suffix recurrence with the source
loss. Any fixed polynomial decay is available at fixed depth. -/
noncomputable section
namespace WideReachedSourceTailCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthWindowCase (Sampler)
open BitAuxiliaryNumberSchedule (Frame)
open WideReachedSuffixDebitCm (Resident status total added cap Compatible)
open LateAuxiliaryRowDebit (factor seed)
open AuxiliaryScheduleBounds (intervalPrimes)
open AuxiliaryRowRecurrence (term termEq)
open scoped Classical

set_option maxRecDepth 22500
set_option maxHeartbeats 5700000

theorem mass_eq {N n M : ℕ} (base : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (rows : List Frame) :
    let C := intervalPrimes base (cap base rows)
    letI : ∀ q : (C : Type), NeZero q.val := fun q=>⟨((mem_filter.mp q.property).2).ne_zero⟩
    RetimedWideSameFieldRecurrenceCm.mass (M:=M) u f (fun q : (C : Type)=>q.val)
      (fun q=>status resident rows q.val)=total (M:=M) base u f resident rows := by
  intro C
  let _ : ∀ q : (C : Type), NeZero q.val := fun q=>⟨((mem_filter.mp q.property).2).ne_zero⟩
  unfold RetimedWideSameFieldRecurrenceCm.mass total
  change (∑ q : (C : Type), AuxiliaryChildDebit.childMass (M:=M) u f (status resident rows q.val)/(q.val:ℝ))=
    ∑l∈C,term (M:=M) u f (status resident rows) l
  rw [show (univ : Finset (C : Type))=C.attach from univ_eq_attach _,←sum_attach C (fun l=>term (M:=M) u f (status resident rows) l)]
  apply sum_congr rfl
  intro l _
  let _ : Fact l.val.Prime := ⟨(mem_filter.mp l.property).2⟩
  exact (termEq (l:=l.val) u f (status resident rows)).symm

theorem eventual (depth : ℕ) {T : ℝ} (Tpos : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ n M base : ℕ,∀ (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      ∀ (resident : Resident N) (rows : List Frame), Compatible base rows → rows.length=depth+1 →
      (∀ R rs, (R::rs) <:+ rows →
        added (M:=M) u f resident R rs≤factor N*(seed N+sqrt (total (M:=M) base u f resident rs))) →
      ∀ X : ℝ,X≤factor N*(seed N+sqrt (total (M:=M) base u f resident rows)) → X≤(D N)^(-T) := by
  have large : 0<2*(T+145) := by positivity
  filter_upwards [WideReachedSuffixDebitCm.eventual depth large,Dtop.eventually_ge_atTop 2,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop ((T+145)/7)] with N bound d b
  intro n M base u f resident rows linked length charge X loss
  have DP : 0<D N := (by norm_num : (0:ℝ)<2).trans_le d
  have one : 1≤D N := (by norm_num : (1:ℝ)≤2).trans d
  have seedLe : seed N≤(D N)^(-(T+145)) := by
    unfold seed
    apply Real.rpow_le_rpow_of_exponent_le one
    have h := (div_le_iff₀ (by norm_num : (0:ℝ)<7)).mp b
    linarith only [h]
  have suffix := bound n M base u f resident rows linked length charge
  have sqrtLe := sqrt_le_sqrt suffix
  have halve : -(2*(T+145))*(1/2:ℝ)=-(T+145) := by ring
  have root : sqrt ((D N)^(-(2*(T+145))))=(D N)^(-(T+145)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul DP.le,halve]
  rw [root] at sqrtLe
  have weight : 0≤factor N := by unfold factor; positivity
  apply loss.trans
  calc
    _ ≤ factor N*((D N)^(-(T+145))+(D N)^(-(T+145))) :=
      mul_le_mul_of_nonneg_left (add_le_add seedLe sqrtLe) weight
    _ ≤ factor N*(D N*(D N)^(-(T+145))) := by
      apply mul_le_mul_of_nonneg_left _ weight
      rw [←two_mul]
      exact mul_le_mul_of_nonneg_right d (Real.rpow_nonneg DP.le _)
    _ = (D N)^(-T) := by
      calc
        _ = (D N)^(144:ℝ)*((D N)^(1:ℝ)*(D N)^(-(T+145))) := by
          rw [Real.rpow_one]
          simp only [factor,←Real.rpow_natCast,Nat.cast_ofNat]
        _ = _ := by
          rw [←Real.rpow_add DP,←Real.rpow_add DP]
          congr 1
          ring

end WideReachedSourceTailCm

#print axioms WideReachedSourceTailCm.mass_eq
#print axioms WideReachedSourceTailCm.eventual
