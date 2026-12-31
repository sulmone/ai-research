/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateLocalEnvelopeCm
public import NumericPrivateScreenPrefixRateCm
public import NumericPrivateExtractionCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivatePaidRateCm

@[expose] public section

/-! Bound the exact measured collector prefix, including its local
physical work and exit, under the original per-window visit ceilings. -/
noncomputable section
namespace NumericPrivateActualPrefixRateCm

open BitTape BitXCode Filter Finset Real IntegerInputScales
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Charged)
open NumericPrivatePaidTraceCm (ScreenPaid amount localPrice)
open NumericPrivateExtractionCm (Fixed)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (raw rawRate before capVisits)
open private sum_index from NumericPrivatePaidRateCm
open scoped Classical BigOperators Topology

set_option maxRecDepth 33000
set_option maxHeartbeats 6500000

theorem parity_bound {N a : ℕ} (fit : a ≤ N) (response : Option (State a)) :
    NumericPrivateExtractionCm.parityWidth response ≤ 2*N.size := by
  cases response with
  | none => simp [NumericPrivateExtractionCm.parityWidth]
  | some s =>
    unfold NumericPrivateExtractionCm.parityWidth
    apply Finset.sup_le
    intro entry member
    exact NumericPrivateParityRoomCm.entries_fit s fit entry (List.mem_toFinset.mp member)

theorem prefix_rate {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (positive : (0 : ℝ) < ζ)
    (small : (ζ : ℝ) ≤ 1/4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {I : Reduced N}
      (bill : List (Visit I × ℕ)) (_length : bill.length ≤ raw N B ζ)
      (norm : Fin bill.length → Reduced N),
      (∀ t, (bill.get t).1.row.endpoint = .ofAccepted (norm t)) →
      Fixed (bill.map Prod.fst) →
      (∀ e ∈ bill, e.1.parityWidth ≤ 2*N.size) →
      (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
      (∀ i : Fin 10, MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm ≤ capVisits N B ζ i) →
      ((amount (raw N B ζ) (PrivatePlanInputCm.context (raw N B ζ)) PrivatePlanInputCm.caps bill+1 : ℕ) : ℝ) ≤
        exp ((2*(B : ℝ)-1/8000)*H N) := by
  let a : ℝ := rawRate B ζ
  have rawPositive : 0 < a := by
    dsimp [a,rawRate]
    push_cast
    linarith only [base,positive]
  have countLimit := (LatePrivateCutoffs.units_limit rawPositive).eventually
    (gt_mem_nhds (show a < a+1/100 by linarith))
  filter_upwards [NumericPrivateScreenPrefixRateCm.charged_prefix_rate base positive,
    NumericPrivateLocalEnvelopeCm.uniform_rate rawPositive,countLimit,eventually_gt_atTop (0 : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (8000*log 3)] with N screen localBound order npos Hpos room
  intro rh grh I bill length norm aligned fixed parity paid quota
  let fee := fun e : Visit I × ℕ => localPrice (raw N B ζ) (PrivatePlanInputCm.context (raw N B ζ))
    PrivatePlanInputCm.caps e.1
  have cost (e : Visit I × ℕ) (member : e ∈ bill) : (fee e : ℝ) ≤ exp ((1/100 : ℝ)*H N) := by
    let data : NumericPrivateLocalEnvelopeCm.Data :=
      ⟨N,raw N B ζ,npos,I,e.1,fixed _ (List.mem_map.mpr ⟨e,member,rfl⟩),parity e member⟩
    exact localBound data rfl rfl
  have alignedA (t : Fin bill.length) : (bill.get t).1.row.endpoint.a = (norm t).a :=
    congrArg PrivateCanonicalProduct.PairCode.a (aligned t)
  have fits (t : Fin bill.length) : (norm t).a ≤ N := by
    rw [← alignedA t]
    exact (bill.get t).1.fits
  let work := fun t : Fin bill.length => (bill.get t).2
  have reached (t : Fin bill.length) :
      ∃ (s : State (norm t).a) (coins : List Bool) (out : Option (State (norm t).a)) (tail : List Bool),
        Charged rh grh N (List.ofFn (TenScreenNumericCm.window N)) s coins out tail (work t) := by
    rw [← alignedA t]
    obtain ⟨coins,tail,seen⟩ := paid (bill.get t) (List.get_mem _ _)
    exact ⟨_,coins,_,tail,seen⟩
  let target : ℝ := exp ((2*(B : ℝ)-1/4000)*H N)
  have screened := screen rh grh bill.length length norm fits work reached quota
  have screenList : (bill.map Prod.snd).sum = ∑ t : Fin bill.length, work t :=
    sum_index bill rfl Prod.snd
  have coefficient : (2*(B+ζ/2 : ℚ) : ℝ)-1/2000 ≤ 2*(B : ℝ)-1/4000 := by
    push_cast
    linarith only [small]
  have screenPrice : ((bill.map Prod.snd).sum : ℝ) ≤ target := by
    rw [screenList,Nat.cast_sum]
    have paidCast : (∑ t : Fin bill.length,(work t:ℝ)) ≤ ∑ t : Fin bill.length,((work t+1:ℕ):ℝ) :=
      Finset.sum_le_sum (fun t _=>Nat.cast_le.mpr (Nat.le_succ (work t)))
    exact paidCast.trans (screened.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coefficient Hpos.le)))
  have listEq : (bill.map fee).sum = ∑ t : Fin bill.length, fee (bill.get t) := sum_index bill rfl fee
  have count : (raw N B ζ : ℝ) ≤ exp ((a+1/100)*H N) := by
    have rawPos : 0 < (raw N B ζ : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact (log_le_iff_le_exp rawPos).mp ((div_lt_iff₀ Hpos).mp order).le
  have localCoeff : a+1/50 ≤ 2*(B : ℝ)-1/4000 := by
    have gap := NumericPrivatePaidRateCm.raw_margin base small
    change a+1/20 ≤ _ at gap
    linarith only [gap]
  have localPriceBound : ((bill.map fee).sum : ℝ) ≤ target := by
    rw [listEq,Nat.cast_sum]
    calc
      _ ≤ ∑ _t : Fin bill.length, exp ((1/100 : ℝ)*H N) :=
        sum_le_sum (fun t _ => cost (bill.get t) (List.get_mem _ _))
      _ = (bill.length : ℝ)*exp ((1/100 : ℝ)*H N) := by simp [sum_const,nsmul_eq_mul]
      _ ≤ exp ((a+1/100)*H N)*exp ((1/100 : ℝ)*H N) :=
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr length).trans count) (exp_pos _).le
      _ = exp ((a+1/50)*H N) := by rw [← exp_add]; congr 1; ring
      _ ≤ target := exp_le_exp.mpr (mul_le_mul_of_nonneg_right localCoeff Hpos.le)
  have one : 1 ≤ target := by
    apply Real.one_le_exp
    exact mul_nonneg (by linarith only [base]) Hpos.le
  have logRoom : log 3 ≤ H N/8000 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 8000)).mpr (by linarith only [room])
  calc
    _ = ((bill.map fee).sum : ℝ)+((bill.map Prod.snd).sum : ℝ)+1 := by
      rw [NumericPrivatePaidTraceCm.amount_split]
      push_cast
      rfl
    _ ≤ 3*target := by linarith only [screenPrice,localPriceBound,one]
    _ = exp (log 3+(2*(B : ℝ)-1/4000)*H N) := by
      rw [exp_add,exp_log (by norm_num : (0 : ℝ) < 3)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [logRoom])

end NumericPrivateActualPrefixRateCm

#print axioms NumericPrivateActualPrefixRateCm.parity_bound
#print axioms NumericPrivateActualPrefixRateCm.prefix_rate
