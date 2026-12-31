/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideDirectSharpFareCm
public import WideRetimedThresholdCm
public import WideReachedStockLiveCm
public import MainTenQuotaNumeralsCm

@[expose] public section

/-! The literal retimed geometry bounds all direct report cutoffs by
the checked stock cutoff. The existing stock genus price pays them. -/
noncomputable section
namespace WideDirectReportGeometryCm

open Filter Real IntegerInputScales BitTape
open BitYBackend (Rate Cost)
open WideAuxNumericScheduleCm (Rates mount first frame threshold)
open AuxiliaryPrintedScales (alphabet alphabetScale)
open RetimedWideGeometryCm (degreeRate rationalCap)
open FifthOwnRationalPopulation (rationalCutoff timeTop)
open LateInternalGatePrices (genus)
open scoped Topology

set_option maxRecDepth 31500
set_option maxHeartbeats 6500000

theorem genus_mono {a b : ℕ} (h : a≤b) : genus a≤genus b := by
  have first := Nat.size_le_size h
  have twice := Nat.size_le_size first
  have numeric := Nat.mul_le_mul first twice
  have root : GuardedCantorRecognition.cutoffBits a≤GuardedCantorRecognition.cutoffBits b := by
    rw [GuardedCantorRecognition.cutoffBitsExact,GuardedCantorRecognition.cutoffBitsExact]
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast numeric))
  unfold genus SmallPart.ceilDiv
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.add_le_add root (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ root) _) _))

theorem stock_alphabet (N : ℕ) : rationalCutoff N=alphabet (83/100) 1024 N := by
  unfold rationalCutoff FifthOwnRationalPopulation.rationalBits AuxiliaryPrintedScales.alphabet
    AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time FifthWindowCase.timeBits FifthWindowCase.mainDegree
  norm_num

theorem stock_units (N : ℕ) : rationalCutoff N=LatePrivateCutoffs.units 1024 N := by
  exact (stock_alphabet N).trans (WideRetimedThresholdCm.common 1024 N).symm

theorem alphabet_le_stock {d z : ℝ} (dp : 0<d) (zp : 0<z) (edge : z<1024) :
    ∀ᶠ N : ℕ in atTop,alphabet d z N≤rationalCutoff N := by
  obtain ⟨p,low,high⟩ := exists_between edge
  have a := (alphabetScale d z dp zp).eventually (Iio_mem_nhds low)
  have b := (alphabetScale (83/100) 1024 (by norm_num) (by norm_num)).eventually (Ioi_mem_nhds high)
  filter_upwards [a,b,timeTop.eventually_gt_atTop 0] with N small stock pos
  rw [stock_alphabet]
  have ap : 0<(alphabet d z N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bp : 0<(alphabet (83/100) 1024 N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact Nat.cast_le.mp ((Real.log_lt_log_iff ap bp).mp
    (((div_lt_iff₀ pos).mp small).trans ((lt_div_iff₀ pos).mp stock))).le

theorem iter_range (r : Rates) (rad : (r.rational:ℝ)=rationalCap)
    (lo : (95/100:ℝ)≤r.base) (hi : (r.base:ℝ)≤24/25)
    (eps : 0≤(r.reserve:ℝ)) (small : (r.reserve:ℝ)≤1/10000) (i : ℕ) :
    r.base≤r.iter i ∧ (r.iter i:ℝ)<1024 := by
  induction i with
  | zero =>
    refine ⟨le_max_left _ _,?_⟩
    rw [r.iter_real rad]
    change max (r.base:ℝ) (RetimedWideGeometryCm.sourceChild r.base r.reserve)<1024
    exact max_lt (hi.trans_lt (by norm_num)) (RetimedWideGeometryCm.bounds lo hi eps small).2.2.2.2.2.2
  | succ i ih =>
    refine ⟨le_max_left _ _,?_⟩
    have above : (r.base:ℝ)≤(r.iter i:ℝ) := by exact_mod_cast ih.1
    have step := (RetimedWideGeometryCm.contraction lo hi eps small above).2
    have next : (r.iter (i+1):ℝ)=RetimedWideGeometryCm.child r.base r.reserve (r.iter i) := r.child_real rad _
    rw [next]
    linarith only [step,ih.2,above]

theorem eventual (r : Rates) (rad : (r.rational:ℝ)=rationalCap)
    (lo : (95/100:ℝ)≤r.base) (hi : (r.base:ℝ)≤24/25)
    (eps : 0≤(r.reserve:ℝ)) (small : (r.reserve:ℝ)≤1/10000) :
    ∀ᶠ N : ℕ in atTop,∀ f : Public.Field N,
      f.d=ActualFieldDegree.degree (degreeRate r.base) N →
      (mount r f).rational≤rationalCutoff N ∧
      ∀ R,(mount r f).field.Active R → R.child≤rationalCutoff N := by
  have bp : (0:ℝ)<r.base := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<degreeRate r.base := by unfold degreeRate; positivity
  have rat := alphabet_le_stock (d:=degreeRate r.base) dp
    (by norm_num [rationalCap] : 0<rationalCap) (by norm_num [rationalCap] : rationalCap<1024)
  have children (i : Fin 26) : ∀ᶠ N : ℕ in atTop,
    alphabet (WideRetimedThresholdCm.cutDegree r (r.iter i.val)) (r.iter i.val) N≤rationalCutoff N := by
    obtain ⟨above,below⟩ := iter_range r rad lo hi eps small i.val
    have pos : (0:ℝ)<(r.iter i.val:ℝ) := bp.trans_le (by exact_mod_cast above)
    exact alphabet_le_stock (WideRetimedThresholdCm.positive r bp _) pos below
  filter_upwards [rat,eventually_all.mpr children] with N ration old
  intro f degree
  refine ⟨?_,?_⟩
  · change WideAuxNumericScheduleCm.rationalCutoff r N f.d≤_
    rw [WideAuxHandoffCm.cutoff r degree rad]
    exact ration
  · intro R active
    change R∈first r N f.d::List.ofFn (fun i : Fin 25=>frame r N f.d i.val) at active
    rcases List.mem_cons.mp active with firstEq|other
    · subst R
      rw [WideRetimedThresholdCm.source r degree]
      exact old ⟨0,by decide⟩
    · obtain ⟨i,eq⟩ := List.mem_ofFn.mp other
      subst R
      rw [WideRetimedThresholdCm.inner r degree i.val]
      exact old ⟨i.val+1,by omega⟩

def payment {N : ℕ} (r : Rates) (f : Public.Field N) (W : ℕ) :=
  WideDirectDescentCm.reportUnit (mount r f) W*genus (rationalCutoff N)

theorem scheduled {X : ℕ→Type} (r : Rates) (rad : (r.rational:ℝ)=rationalCap)
    (lo : (95/100:ℝ)≤r.base) (hi : (r.base:ℝ)≤24/25)
    (eps : 0≤(r.reserve:ℝ)) (small : (r.reserve:ℝ)≤1/10000)
    (field : ∀ N,X N→Public.Field N) {W : Cost X} (physical : Rate 0 W)
    (degree : ∀ᶠ N : ℕ in atTop,∀ x,(field N x).d=ActualFieldDegree.degree (degreeRate r.base) N) :
    Rate 0 (fun N x=>(mount r (field N x)).rational.size) ∧
    Rate 0 (fun N x=>genus (mount r (field N x)).rational) ∧
    Rate 0 (fun N x=>payment r (field N x) (W N x)) ∧
    (∀ᶠ N : ℕ in atTop,∀ x,∀ R,(mount r (field N x)).field.Active R →
      WideDirectDescentCm.reportUnit (mount r (field N x)) (W N x)*genus R.child≤payment r (field N x) (W N x)) := by
  have widthStock : Rate (X:=X) 0 (fun N _=>(rationalCutoff N).size) := by
    have estimated := (RetimedMainFloorSharpRateCm.units_rate (X:=X) (b:=1024) (by norm_num)).size
    simpa only [stock_units] using estimated
  have stock := MainTenQuotaNumeralsCm.rational_rate
  have genusStock : Rate (X:=X) 0 (fun N _=>genus (rationalCutoff N)) :=
    ⟨stock.sign,fun η h=>(stock.bound η h).mono fun N q _=>q ()⟩
  have exactGeometry := (eventual r rad lo hi eps small).and degree
  have first := widthStock.mono (exactGeometry.mono fun N known x=>
    Nat.size_le_size (known.1 (field N x) (known.2 x)).1)
  have second := genusStock.mono (exactGeometry.mono fun N known x=>
    genus_mono (known.1 (field N x) (known.2 x)).1)
  have span : Rate 0 (fun N x=>(mount r (field N x)).span (W N x)) :=
    ((Public.span_rate physical).add ((Rate.c 4).left first)).add (.c 1)
  have unit : Rate 0 (fun N x=>WideDirectDescentCm.reportUnit (mount r (field N x)) (W N x)) :=
    ((Rate.bits.add span).add (.c 2)).pow _
  have reports := unit.left genusStock
  exact ⟨first,second,reports,exactGeometry.mono fun N known x R active=>
    Nat.mul_le_mul_left _ (genus_mono ((known.1 (field N x) (known.2 x)).2 R active))⟩

end WideDirectReportGeometryCm

#print axioms WideDirectReportGeometryCm.eventual
#print axioms WideDirectReportGeometryCm.scheduled
