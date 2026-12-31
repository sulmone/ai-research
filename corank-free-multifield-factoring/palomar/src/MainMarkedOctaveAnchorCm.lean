/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveNormalizationCm
public import Wave3GMainRetimedRefCompare
public import Wave3GMainRetimedSite

@[expose] public section

/-! The actual marked site reference is bounded by the scalar
anchor of the same complete parent octave. -/
noncomputable section
namespace MainMarkedOctaveAnchorCm

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GPrivateTenMainInputs (δ degree fieldHeight width sigma sigma_pos)
open Wave3GMainRetimedSite (siteOf radius)
open MainMarkedOctaveNormalizationCm (anchor)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6300000

theorem compare (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) {n q y Q r : ℕ} (e e' P : ℕ),
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → 0<q → 64 ≤ N.size → M*V ≤ N →
      ∀ lo : 2^e' ≤ P,∀ hi : 2*P ≤ 2^e,∀ {s : ZMod q} {v : ℕ×ℕ} (pv : PointData q y M V Q r s v),
      let o : Mode e e' 1 zero_lt_one := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      let h := (siteOf pv).h
      let X := radius B N n q h v
      let A := anchor N e B q
      (24/25:ℝ)*H N ≤ levelY e' → levelY e' ≤ workScale N → 2 ≤ X → 2 ≤ A →
      AxisBounds N e e' X → AxisBounds N e e' A →
      ref o.ask ⌊X⌋₊ h ≤ AuxiliaryOuterBand.factor 1*ref o.ask ⌊A⌋₊ (M*V) := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GMainRetimedRefCompare.compare rh grh 1 zero_lt_one,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<1 by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1] with N ref dim scale
  intro B n q y Q r e e' P M V deg qp big hN lo hi s v pv o h X A Ylo Yhi X2 A2 Xaxis Aaxis
  let c := 8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)
  let live := siteOf pv
  have Vp : 0<V := (Nat.zero_le _).trans_lt (pv.below.trans_le live.right)
  have Mp : 0<M := Nat.pos_of_mul_pos_right (live.pos.trans_le live.high)
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
  have σ0 : 0<(sigma N B:ℝ) := Nat.cast_pos.mpr (sigma_pos B big)
  have cp : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos j0 _)) σ0) (Nat.cast_pos.mpr qp)
  let top : AuxiliaryOuterReferences.Site M V :=
    ⟨M*V,V,0,Nat.mul_pos Mp Vp,by
      push_cast
      exact div_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),
      le_rfl,div_le_self (Nat.cast_nonneg _) (by norm_num),le_rfl,le_rfl,zero_le_one⟩
  have rp : 0<rootScale N := by linarith only [scale]
  have dU : ((n+2:ℕ):ℝ) ≤ 2048*rootScale N := by
    rw [deg]
    have h := ((div_lt_iff₀ rp).mp dim).le
    change (degree N:ℝ) ≤ 1*rootScale N at h
    linarith only [h,rp.le]
  have Aeq : PhysicalOuterSpan.axis (n+2) c top.h top.b top.t=A := by
    unfold A anchor MainRetimedMarkedAxisCm.axis
    rw [←deg]
    simp only [top,Nat.cast_zero,zero_div]
    rfl
  have Xeq : PhysicalOuterSpan.axis (n+2) c live.h live.b live.t=X := rfl
  have shape (v : AuxiliaryOuterReferences.Site M V) (x : ℝ)
      (eq : PhysicalOuterSpan.axis (n+2) c v.h v.b v.t=x) (pos : 2 ≤ x) (bounds : AxisBounds N e e' x) :
      2 ≤ PhysicalOuterSpan.axis (n+2) c v.h v.b v.t ∧
        AxisBounds N e e' (PhysicalOuterSpan.axis (n+2) c v.h v.b v.t) := by
    rw [eq]
    exact ⟨pos,bounds⟩
  have left := shape top A Aeq A2 Aaxis
  have right := shape live X Xeq X2 Xaxis
  have out := ref (n+2) e e' c top live o Mp Vp (by omega) dU cp hN Ylo Yhi left.1 right.1 left.2 right.2
  rw [Aeq,Xeq] at out
  exact out

end MainMarkedOctaveAnchorCm

#print axioms MainMarkedOctaveAnchorCm.compare
