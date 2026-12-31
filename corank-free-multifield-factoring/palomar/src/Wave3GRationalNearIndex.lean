/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryCroppedDensity
public import AuxiliaryFieldGeometry
public import OriginalUniformSignedScales
public import FifthOwnRationalPopulation
import all AuxiliaryCroppedDensity
import all AuxiliaryFieldGeometry
import all OriginalUniformSignedScales
import all FifthOwnRationalPopulation

@[expose] public section

noncomputable section
namespace Wave3GRationalNearIndex

open Real Filter IntegerInputScales OriginalUniformSignedScales
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthOwnRationalPopulation (rootScale workScale timeTop workTop tops)
open scoped Topology
set_option maxHeartbeats 2000000

/-- The rational-height saddle index at the rounded peeling cutoff
uses the same uniform smooth-window range as the printed rational grid. -/
theorem actual {κ W a : ℝ} (κp : 0<κ) (Wp : 0<W) (ap : 0<a)
    (lo : a/4096<1/κ) (hi : 1/κ<a) :
    ∀ᶠ N : ℕ in atTop,
    let e := bits κ a N
    let M := height κ N
    let V := alphabet κ W N
    let X := tops M V 1
    let Y := levelY e
    let u := log (X:ℝ)/Y
    64≤e ∧ 1≤X ∧ rootScale N≤4096*u ∧ u≤rootScale N ∧ u≤Y ∧ Y≤u^4 := by
  let C := max 4096 (2/a)
  have C1 : 1≤C := (by norm_num : (1:ℝ)≤4096).trans (le_max_left _ _)
  let L₀ N := log (height κ N:ℝ)+log (alphabet κ W N:ℝ)-log 16
  let U₀ N := log (height κ N:ℝ)+log (alphabet κ W N:ℝ)
  have cv := AuxiliaryCroppedDensity.cutoffWork κ W κp Wp
  have hh := heightScale κ κp
  have low : Tendsto (fun N => L₀ N/workScale N) atTop (𝓝 (1/κ)) := by
    have a := (hh.add cv).sub (workTop.inv_tendsto_atTop.const_mul (log 16))
    simp only [add_zero,mul_zero,sub_zero] at a
    exact a.congr (fun N => by dsimp only [L₀,Pi.inv_apply];ring)
  have high : Tendsto (fun N => U₀ N/workScale N) atTop (𝓝 (1/κ)) := by
    have a := hh.add cv
    simp only [add_zero] at a
    exact a.congr (fun N => by dsimp only [U₀];rw [add_div])
  have cut := alphabetScale κ a κp ap
  have cutWork := AuxiliaryCroppedDensity.cutoffWork κ a κp ap
  have cutLow := cut.eventually (lt_mem_nhds (half_lt_self ap))
  have small := cutWork.eventually (gt_mem_nhds (show 0<C from zero_lt_one.trans_le C1))
  have below := (low.sub (cut.div_const 4096)).eventually (lt_mem_nhds (sub_pos.mpr lo))
  have above := (high.sub cut).eventually (gt_mem_nhds (sub_neg.mpr hi))
  filter_upwards [below,above,cutLow,small,workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 32,saddleScale C 1 C1]
    with N lower upper lowY highY Wp' Hp M32 saddles
  intro e M V X Y u
  have Vp : 0<V := Nat.pow_pos (by decide)
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr Vp
  have XV : 1≤X := by
    change 1≤M*V/8
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    exact (by decide : 1*8≤32).trans (M32.trans (Nat.le_mul_of_pos_right _ Vp))
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr XV
  have eq : M*V%8+8*X=M*V := Nat.mod_add_div (M*V) 8
  have cap : (M:ℝ)*V/16≤X := by
    have b := Nat.mod_lt (M*V) (by decide : 0<8)
    have h : M*V≤16*X := by omega
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    exact_mod_cast (h.trans_eq (Nat.mul_comm 16 X))
  have al : L₀ N≤log (X:ℝ) := by
    have z := log_le_log (div_pos (mul_pos mp vp) (by norm_num : (0:ℝ)<16)) cap
    rw [log_div (mul_pos mp vp).ne' (by norm_num),log_mul mp.ne' vp.ne'] at z
    exact z
  have yl : Y/H N>a/2 := lowY
  have yu : Y/workScale N<C := highY
  have Yp : 0<Y := by simpa only [zero_mul] using (lt_div_iff₀ Hp).mp ((half_pos ap).trans yl)
  have upL : log (X:ℝ)≤U₀ N := by
    have h : (X:ℝ)≤(M:ℝ)*V := by exact_mod_cast Nat.div_le_self (M*V) 8
    have q := log_le_log Xp h
    rwa [log_mul mp.ne' vp.ne'] at q
  have eW : workScale N=rootScale N*H N := rfl
  have rootEq : (Y/H N)*workScale N=Y*rootScale N := by
    rw [eW]
    field_simp [Hp.ne']
  have lo' := mul_lt_mul_of_pos_right lower Wp'
  have hi' := mul_lt_mul_of_pos_right upper Wp'
  change 0*workScale N<(L₀ N/workScale N-(Y/H N)/4096)*workScale N at lo'
  change (U₀ N/workScale N-Y/H N)*workScale N<0*workScale N at hi'
  rw [zero_mul,sub_mul,div_mul_cancel₀ _ Wp'.ne',
    show (Y/H N)/4096*workScale N=((Y/H N)*workScale N)/4096 by ring,rootEq] at lo'
  rw [zero_mul,sub_mul,div_mul_cancel₀ _ Wp'.ne',rootEq] at hi'
  have uLow : rootScale N≤4096*u := by
    change rootScale N≤4096*(log (X:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    linarith only [lo',al]
  have uHigh : u≤rootScale N := by
    change log (X:ℝ)/Y≤rootScale N
    rw [div_le_iff₀ Yp]
    linarith only [hi',upL]
  have ro : 0<rootScale N := pos_of_mul_pos_left (show 0<rootScale N*H N from Wp') Hp.le
  have u0 : 0≤u := by linarith only [uLow,ro]
  have Ylo : H N≤C*Y := by
    have q := mul_le_mul_of_nonneg_right (le_max_right 4096 (2/a)) Yp.le
    have y := (lt_div_iff₀ Hp).mp yl
    have l := (le_div_iff₀ ap).mpr (by linarith only [y] : H N*a≤2*Y)
    exact (l.trans_eq (by ring)).trans q
  obtain ⟨w,_,l,h,_,_,_⟩ := saddles e u
    (uLow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) u0))
    (uHigh.trans (le_mul_of_one_le_left ro.le C1)) Ylo ((div_lt_iff₀ Wp').mp yu).le
  exact ⟨w,XV,uLow,uHigh,l,h⟩

end Wave3GRationalNearIndex

#print axioms Wave3GRationalNearIndex.actual
