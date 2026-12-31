/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGridCellsCm
public import RetimedWideCarrierCm
public import Batteries.Tactic.OpenPrivate
import all RetimedWideCarrierCm

@[expose] public section

/-! The literal retained rational populations before and after a
prime mark pay an explicit reciprocal comparison. -/
noncomputable section
namespace RetimedWideRationalRatioCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryTaggedPopulation
open RetimedWideGeometryCm (degreeRate rationalCap)
open private loss_bound from RetimedWideCarrierCm
open scoped Classical Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

theorem actual (rh : RiemannHypothesis) {β W δr T : ℝ}
    (lo : 95/100≤β) (wp : 0<W) (dr : 0<δr) (tp : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ q p : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      0<p → p≤alphabet δr T N → q.Prime → (1/2:ℝ)*H N≤log (q:ℝ) →
      reference 1 p y M V/4≤(q:ℝ)*reference q p y M V ∧
      (q:ℝ)*reference q p y M V≤reference 1 p y M V := by
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  have ap : 0<rationalCap := by norm_num [rationalCap]
  have small : 1/d/(3*rationalCap)+1/1000≤(251/1000:ℝ) := by
    have loss := loss_bound lo
    change 1/d/(3*rationalCap)≤1/4 at loss
    linarith only [loss]
  have Vtop := AuxiliaryRationalReference.alphTop d W dp wp
  filter_upwards [AuxiliaryRationalNumerators.actual rh d W d rationalCap δr T (1/1000)
    dp wp dp ap dr tp (by norm_num),Vtop.eventually (den rh),Vtop.eventually_gt_atTop 1,
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop 100] with N numerator lower wide high large
  intro q p d' M V y pp pcap pr qL
  let A := nums y M V p
  let A' := tagNumerators q y M V p
  let B := keptDen V 1 p
  let B' := keptDen V q p
  let s := 1/d/(3*rationalCap)+1/1000
  let z := tops M V p
  have z0 : 0≤(z:ℝ) := Nat.cast_nonneg _
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have H0 : 0≤H N := (by norm_num : (0:ℝ)≤100).trans large
  have A'_sub : A'⊆A := by
    intro u hu
    change u∈tagNumerators 1 y M V p
    obtain ⟨interval,smooth,_⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨interval,smooth,Nat.coprime_one_right _⟩
  have qlarge : 16*exp (s*H N)≤(q:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) q0).mp
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    have h := mul_le_mul_of_nonneg_right small H0
    have log16 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
    change s*H N≤(251/1000:ℝ)*H N at h
    linarith only [h,qL,large,log16]
  have Acompare : (A.card:ℝ)≤2*A'.card := by
    have drop := AuxiliaryTaggedPopulation.eraseTag q p y M V pr
    have cut : (A.card:ℝ)≤A'.card+(z/q:ℕ) := by exact_mod_cast drop
    have raw := (numerator p pp pcap).2
    have lost : ((z/q:ℕ):ℝ)≤(z:ℝ)*exp (-(s*H N))/16 := calc
      _ ≤ (z:ℝ)/q := Nat.cast_div_le
      _ ≤ (z:ℝ)/(16*exp (s*H N)) := div_le_div_of_nonneg_left z0 (mul_pos (by norm_num) (exp_pos _)) qlarge
      _ = _ := by rw [exp_neg]; ring
    change (z:ℝ)*exp (-(s*H N))/8≤(A.card:ℝ) at raw
    linarith only [cut,raw,lost]
  have oneOut : 1∉dens V := fun h=>(denominatorData h).1.ne_one rfl
  have Beq : B'=B.erase q := by
    unfold B B' keptDen
    rw [Finset.erase_eq_of_notMem oneOut]
    ext u
    simp only [mem_erase]
    exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩
  have B'_sub : B'⊆B := by rw [Beq]; exact erase_subset _ _
  have Bpositive : 0<B'.card := Nat.cast_pos.mp
    ((div_pos (Nat.cast_pos.mpr (zero_lt_one.trans wide))
      (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr wide)))).trans_le (lower q p))
  have Bcompare : (B.card:ℝ)≤2*B'.card := by
    have drop : B.card≤B'.card+1 := by
      rw [Beq]
      by_cases h:q∈B
      · rw [card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    exact_mod_cast (show B.card≤2*B'.card by omega)
  have eq : (q:ℝ)*reference q p y M V=(A'.card:ℝ)*B'.card/M := by
    change (q:ℝ)*((A'.card:ℝ)*B'.card/((q:ℝ)*M))=(A'.card:ℝ)*B'.card/M
    field_simp [q0.ne',Nat.cast_ne_zero.mpr high.ne']
  have base : reference 1 p y M V=(A.card:ℝ)*B.card/M := by
    change (A.card:ℝ)*B.card/(((1:ℕ):ℝ)*(M:ℝ))=_
    norm_num
  rw [eq,base]
  refine ⟨?_,?_⟩
  · have b := mul_le_mul Acompare Bcompare (Nat.cast_nonneg _) (by positivity : (0:ℝ)≤2*A'.card)
    have c := div_le_div_of_nonneg_right b (Nat.cast_nonneg M : (0:ℝ)≤M)
    exact (div_le_div_of_nonneg_right c (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr (card_le_card A'_sub)) (Nat.cast_le.mpr (card_le_card B'_sub))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end RetimedWideRationalRatioCm

#print axioms RetimedWideRationalRatioCm.actual
