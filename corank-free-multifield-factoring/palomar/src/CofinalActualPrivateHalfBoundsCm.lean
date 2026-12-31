/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateHalfRateCm
public import CofinalPrivateEarlySizeRatesCm
public import CofinalSelectedNativePlanCm
public import CofinalPrivateQuotaHistoryJoinCm

@[expose] public section

/-! Join priced outer terms and the actual collector at the literal plan's
generated binary cutoff. -/
noncomputable section
namespace CofinalActualPrivateHalfBoundsCm

open BitTape BitXCode BitYBackend Filter Real IntegerInputScales
open ScheduledNativeClockCm (gen cutoff)
open CofinalScheduleBudgetSplitCm (reserve)
open CofinalPrivateSizeRatesCm (B ζ Completed completed_rate)
open CofinalPrivateEarlySizeRatesCm (Early rate)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateQuotaHistoryJoinCm (visitsCount bill_counts)
open NumericPrivatePaidTraceCm (ScreenPaid)
open NumericPrivateExtractionCm (Fixed)
open ScheduledPrivateTraceCm (Visit)
open KalaiClassLaw (Reduced)
open Wave3GPrivateTenCenteredVisit (raw rawRate capVisits)
open CofinalPrivateHalfRateCm (collect completedCost earlyCost completed_split early_split)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7800000

private theorem half_envelope (k : ℕ) (a b : ℝ)
    (ar : a < (BitYCutoffCm.coefficient (gen k):ℝ))
    (br : b < (BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ n m : ℕ, (n:ℝ) ≤ exp (a*H N) → (m:ℝ) ≤ exp (b*H N) →
      n+2*m ≤ reserve k N := by
  let c := max a b
  let d := ((BitYCutoffCm.coefficient (gen k):ℝ)-c)/2
  have strict : c < (BitYCutoffCm.coefficient (gen k):ℝ) := max_lt ar br
  have dp : 0 < d := half_pos (sub_pos.mpr strict)
  have inner : c+d < (BitYCutoffCm.coefficient (gen k):ℝ) := by
    dsimp only [d]
    linarith only [strict]
  filter_upwards [BitYCutoff.lower (BitYCutoffCm.f_pos (gen k)) (BitYCutoffCm.f_limit (gen k)) inner,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 6/d),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N clock room H0
  intro n m nh mh
  have nr := nh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left a b) H0))
  have mr := mh.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right a b) H0))
  have factor : 6*exp (c*H N) ≤ exp ((c+d)*H N) := by
    have h := (div_le_iff₀ dp).mp room
    rw [← exp_log (by norm_num : (0:ℝ)<6), ←exp_add,exp_le_exp,add_mul]
    linarith only [h]
  have paid : 2*(n+2*m) ≤ cutoff k N := by
    have clock' : exp ((c+d)*H N) ≤ (cutoff k N:ℝ) := clock
    exact_mod_cast (show (2:ℝ)*((n:ℝ)+2*(m:ℝ)) ≤ (cutoff k N:ℝ) by
      linarith only [nr,mr,factor.trans clock'])
  unfold reserve
  omega

private theorem collector (p : Parameters) (base : (19/20:ℝ) ≤ B p)
    (zp : (0:ℝ) < ζ p) (small : (ζ p:ℝ) ≤ 1/4000) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],
      u*v = N → ∀ (pos : 0 < u*v) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      {I : Reduced (u*v)} (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        visits.length ≤ raw (u*v) (B p) (ζ p) → Fixed visits →
        (∀ i, visitsCount visits i ≤ capVisits (u*v) (B p) (ζ p) i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill,e.1.parityWidth ≤ 2*(u*v).size) →
        (∀ e ∈ bill,ScreenPaid rh grh e.1 e.2) →
        (collect (privateQuery p (u*v) pos) bill:ℝ) ≤ exp ((2*(B p:ℝ)-1/8000)*H (u*v)) := by
  filter_upwards [NumericPrivateActualPrefixRateCm.prefix_rate base zp small] with N paid
  intro u v _ _ same pos rh grh I visits bill length fixed counts order widths charges
  subst N
  let norm := fun t : Fin bill.length => NumericPrivateVisitNormCm.norm (u:=u) (v:=v) I (bill.get t).1.draw
  have size : bill.length = visits.length := by rw [←order,List.length_map]
  have exactFixed : Fixed (bill.map Prod.fst) := by rw [order]; exact fixed
  have billCounts := bill_counts visits bill order (capVisits (u*v) (B p) (ζ p)) counts
  have billed := paid rh grh bill (size.trans_le length) norm
    (fun t => NumericPrivateVisitNormCm.visit (u:=u) (v:=v) (bill.get t).1)
    exactFixed widths charges billCounts
  have amountLe : collect (privateQuery p (u*v) pos) bill ≤
      NumericPrivatePaidTraceCm.amount (raw (u*v) (B p) (ζ p))
        (PrivatePlanInputCm.context (raw (u*v) (B p) (ζ p))) PrivatePlanInputCm.caps bill+1 := by
    unfold collect NumericPrivatePaidHistoryCm.context
    rw [PrivateArrayQuotaMountCm.raw_eq]
    exact Nat.le_add_right _ 1
  exact (Nat.cast_le.mpr amountLe).trans billed

theorem budgets (p : Parameters) (knobs probe rest : T) (k padding : ℕ)
    (base : (19/20:ℝ) ≤ B p) (zp : (0:ℝ) < ζ p) (small : (ζ p:ℝ) ≤ 1/4000)
    (room : 2*(B p:ℝ) < (BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],
      u*v = N → ∀ (pos : 0 < u*v) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      {I : Reduced (u*v)} (visits : List (Visit I)) (bill : List (Visit I × ℕ)),
        visits.length ≤ raw (u*v) (B p) (ζ p) → Fixed visits →
        (∀ i, visitsCount visits i ≤ capVisits (u*v) (B p) (ζ p) i) →
        bill.map Prod.fst = visits → (∀ e ∈ bill,e.1.parityWidth ≤ 2*(u*v).size) →
        (∀ e ∈ bill,ScreenPaid rh grh e.1 e.2) →
        let q := privateQuery p (u*v) pos
        let f := cutoff k (u*v)
        completedCost q knobs probe rest padding f f I visits bill ≤ reserve k (u*v) ∧
          ∀ J d, BitXHeap.Safe (u*v) d → BitTape.Private.Endpoint.result I J = .factor d →
          earlyCost q knobs probe rest padding f f I J d visits bill ≤ reserve k (u*v) := by
  have bp : (0:ℝ) < B p := (by norm_num : (0:ℝ) < 19/20).trans_le base
  have gap : (rawRate (B p) (ζ p):ℝ)+1/100 < 2*(B p:ℝ) := by
    unfold rawRate
    push_cast
    linarith only [base,small]
  have finalGap : 2*(B p:ℝ)-1/8000 < (BitYCutoffCm.coefficient (gen k):ℝ) := by
    linarith only [room]
  filter_upwards [(completed_rate p knobs probe rest k padding bp zp).bound (1/100) (by norm_num),
    (rate p knobs probe rest k padding bp zp).bound (1/100) (by norm_num),collector p base zp small,
    half_envelope k _ _ (gap.trans room) finalGap] with N completed early billBound split
  intro u v _ _ same pos rh grh I visits bill length fixed quota order widths charges q f
  subst N
  let c : Completed p (u*v) := ⟨pos,I,visits,by rw [PrivateArrayQuotaMountCm.raw_eq]; exact length⟩
  have charge := billBound u v rfl pos rh grh visits bill length fixed quota order widths charges
  constructor
  · dsimp only [q,f]
    have hsplit := completed_split (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I visits bill
    have exactCost : completedCost (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I visits [] =
        NumericPrivateCompletedOuterRateCm.cost (CofinalPrivateSizeRatesCm.completed p knobs probe rest k padding (u*v) c) := by
      unfold completedCost CofinalNativePrivateLandingCm.prefixFee CofinalPrivateHistoryReceiptCm.source
        NumericPrivateCompletedOuterRateCm.cost CofinalPrivateSizeRatesCm.completed CofinalPrivateSizeRatesCm.data
      dsimp only [c]
      simp only [Compact.source,Compact.setup,Compact.bin_len]
      omega
    have normal : (completedCost (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I visits [] : ℝ) ≤
        exp (((rawRate (B p) (ζ p):ℝ)+1/100)*H (u*v)) := by rw [exactCost]; exact completed c
    exact hsplit.trans_le ((by omega : completedCost (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I visits [] + collect (privateQuery p (u*v) pos) bill ≤
      completedCost (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I visits [] + 2*collect (privateQuery p (u*v) pos) bill).trans
      (split _ _ normal charge))
  · intro J d safe hit
    dsimp only [q,f]
    have hsplit := early_split (privateQuery p (u*v) pos) knobs probe rest padding (cutoff k (u*v)) (cutoff k (u*v)) I J d visits bill
    let w : Early p (u*v) := ⟨c,J,d,safe,hit⟩
    exact hsplit.trans_le (split _ _ (early w) charge)

end CofinalActualPrivateHalfBoundsCm

#print axioms CofinalActualPrivateHalfBoundsCm.budgets
