/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import AuxiliaryExecutedHeight
public import PhysicalAuxiliaryBaseCenter
import all AuxiliaryExecutedHeight
import all PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! Reached wide report arguments use the actual auxiliary degree
and finite coefficient support. -/
noncomputable section
namespace RetimedWideExecutionArithmeticCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryExecutedFrame
open FiniteGaussianCost (radius)
open MainParentChildIncidences (tapeForm)
open FifthChildRationalPopulation (rawBox)
open FieldIncidences (Point)
open scoped Classical Topology

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

theorem heightPow (d : ℝ) (N : ℕ) : (height d N)^(degree d N)≤N := by
  have d3 : 3≤degree d N := (rounding _).2.1
  have d0 : (degree d N:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have bound := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1/(degree d N:ℝ)))
  change ((height d N):ℝ)≤(N:ℝ)^(1/(degree d N:ℝ)) at bound
  have hi := pow_le_pow_left₀ (Nat.cast_nonneg (height d N) : (0:ℝ)≤height d N) bound (degree d N)
  rw [←Real.rpow_natCast ((N:ℝ)^_),←Real.rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel d0,rpow_one] at hi
  exact_mod_cast hi

theorem heightLe (d : ℝ) {N : ℕ} (pos : 0<N) : height d N≤N := by
  have d3 : 3≤degree d N := (rounding _).2.1
  have dp : (0:ℝ)<degree d N := Nat.cast_pos.mpr (by omega)
  have e : (1:ℝ)/(degree d N:ℝ)≤1 :=
    (div_le_one dp).mpr (Nat.one_le_cast.mpr (by omega))
  have n : (1:ℝ)≤N := Nat.one_le_cast.mpr pos
  have hi := Real.rpow_le_rpow_of_exponent_le n e
  rw [rpow_one] at hi
  exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hi

private theorem radiusScale :
    Tendsto (fun N=>log (radius (noise N) N.size:ℝ)/FifthOwnRationalPopulation.workScale N) atTop (𝓝 0) := by
  have s := noiseCost.add (logBitCost.const_mul 10)
  rw [mul_zero,add_zero] at s
  apply s.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N p
  have jpos : (N.size:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.size_pos.mpr p).ne'
  have npos : (noise N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.pow_pos (by decide)).ne'
  simp only [radius,Nat.cast_mul,Nat.cast_pow,log_mul npos (pow_ne_zero _ jpos),log_pow]
  ring

theorem radiusLe (d : ℝ) (dp : 0<d) : ∀ᶠ N : ℕ in atTop,radius (noise N) N.size≤height d N := by
  have h := radiusScale.eventually_lt (heightScale d dp) (one_div_pos.mpr dp)
  filter_upwards [h,FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ)] with N lim wp mp np
  have rpos : (0:ℝ)<radius (noise N) N.size :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.size_pos.mpr np)))
  exact Nat.cast_le.mp ((log_lt_log_iff rpos (Nat.cast_pos.mpr mp)).mp ((div_lt_div_iff_of_pos_right wp).mp lim)).le

theorem coefficients (d : ℝ) (dp : 0<d) (du : d<2) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=degree d N → ∀
    {b : Polynomial (ZMod 2)} (base : BaseFamily N n (height d N) b),
    ∀ Q∈fieldPrimes (height d N),∀ r∈offsets (height d N),∀xs : List (Option ℤ),
    AuxiliaryExecutedHeight.Supported N xs → ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [radiusLe d dp,PhysicalAuxiliaryBaseCenter.sampled d dp du,PhysicalAuxiliaryBaseCenter.scales d dp du,
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_ge_atTop 7] with N rho head large m7
  intro n deg b base Q hQ r hr xs supported i
  let M:=height d N
  let k:=degree d N
  let R:=radius (noise N) N.size
  obtain ⟨pr,_,upper⟩ := fieldPrimeData hQ
  have rq := (offsetLt hQ hr).le
  obtain ⟨anchor,center,eb,_,_⟩ := base.valid Q hQ r hr
  have ic := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q M pr.pos rq upper
    (deg ▸ (head Q hQ)) anchor center eb i.val (Nat.le_of_lt_succ i.isLt)
  have ib : ((base.form Q r) i).natAbs≤(k+3)*M := by
    change |(((base.form Q r) i : ℤ):ℝ)|≤_ at ic
    dsimp only [k]
    rw [←deg]
    rw [←Int.cast_abs,←Nat.cast_natAbs] at ic
    exact_mod_cast ic
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have ux : x.natAbs≤R := by dsimp only [x];split <;> first | exact Nat.zero_le _ | exact supported _
  have uy := supported i.val
  have addend : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(M*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ M*R + M*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul upper ux) (Nat.mul_le_mul (rq.trans upper) uy)
      _ = _ := by ring
  have first := Int.natAbs_add_le ((base.form Q r) i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at first
  have bound : (sampledForm Q r (base.form Q r) xs i).natAbs≤(k+3)*M+4*(M*R) := by
    apply first.trans
    exact Nat.add_le_add ib (by change 2*_≤4*(M*R);omega)
  have dk : k+1≤M := (Nat.lt_two_pow_self (n := k)).trans_le large.1
  have c : k+3≤3*M := by omega
  have cub : (k+3)*M+4*(M*R)≤M^3 := by
    have a := Nat.add_le_add (Nat.mul_le_mul_right M c)
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M rho))
    have b := Nat.mul_le_mul_right (M^2) m7
    nlinarith only [a,b]
  have d3 : 3≤k := (rounding _).2.1
  exact bound.trans (cub.trans ((Nat.pow_le_pow_right (by omega) d3).trans (heightPow d N)))

theorem arguments {N n V : ℕ} (d : ℝ) (m : Mode) (F : FieldIncidences.Form n)
    (Q r : ℕ) (v : Point) (pos : 0<N) (degreeEq : n=degree d N)
    (widthBound : V≤height d N) (hr : r∈offsets (height d N))
    (coeff : ∀i,(F i).natAbs≤N)
    (degreeHeight : 2^degree d N≤height d N)
    (hv : v∈m.domain (height d N) V Q r) :
    AuxiliaryExecutedArguments.rational m.tag Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic m.parent F v≤N^3 := by
  have range {l : ℕ} {s : ZMod l}
      (hv : v∈rawBox l (height d N) (V) Q r s) :
      v.1≤height d N ∧ v.2≤height d N := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hv).1
    exact ⟨(mem_range.mp a).le.trans widthBound,
      ((mem_Ioc.mp b).2.trans (by omega : 3*V/4≤V)).trans widthBound⟩
  have both : v.1≤height d N ∧ v.2≤height d N := by cases m <;> exact range hv
  have M := heightLe d pos
  have dd : n+1≤N := by
    rw [degreeEq]
    exact ((Nat.lt_two_pow_self (n := degree d N)).trans_le degreeHeight).trans_le M
  have nn := MainInternalChildLoop.normHeight F v dd
    (by rw [degreeEq];exact heightPow d N) both.1 both.2 coeff
  have rM : r≤height d N := by have a := (mem_Ioc.mp hr).2;omega
  have rB : AuxiliaryExecutedArguments.height Q r v≤N^3 := by
    unfold AuxiliaryExecutedArguments.height
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul (rM.trans M) (both.2.trans M)).trans ?_)
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ pos
  constructor
  · unfold AuxiliaryExecutedArguments.rational
    split
    · exact (Nat.div_le_self _ _).trans rB
    · exact Nat.zero_le _
  · unfold AuxiliaryExecutedArguments.algebraic
    split
    · exact (Nat.div_le_self _ _).trans nn
    · exact Nat.zero_le _


end RetimedWideExecutionArithmeticCm

#print axioms RetimedWideExecutionArithmeticCm.coefficients
#print axioms RetimedWideExecutionArithmeticCm.arguments
