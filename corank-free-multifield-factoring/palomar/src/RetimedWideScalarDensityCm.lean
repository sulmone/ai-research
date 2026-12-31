/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideScalarBoxCm

@[expose] public section

/-! Convert the RH density on floored endpoints to the exact
real-endpoint density used by the physical progression estimate. -/
noncomputable section
namespace RetimedWideScalarDensityCm

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open RetimedWideGeometryCm (degreeRate rationalLoss)
open scoped Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 4400000

theorem density (rh : RiemannHypothesis) {B W Yc dc K ε : ℝ}
    (lo : 95/100 ≤ B) (hi : B ≤ 24/25) (width : B ≤ W) (cut : B ≤ Yc) (cutDegree : 0 < dc)
    (positive : 0 < ε) (small : ε ≤ 1/100) (uLower : (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Yc)
    (uUpper : (1/degreeRate B+degreeRate B*W)/Yc ≤ 72/25)
    (spectralMargin : (1+Yc)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B) :
    ∀ᶠ N : ℕ in atTop, ∀ q h v p : ℕ, ∀ t : ℝ,
    let d := degreeRate B
    0 < q → 0 < p → 0 < h →
    (height d N : ℝ)*(alphabet d W N : ℝ)/8 ≤ h →
    (h:ℝ) ≤ (height d N : ℝ)*(alphabet d W N : ℝ) →
    (alphabet d W N : ℝ)/2 ≤ v → v ≤ alphabet d W N →
    0 ≤ t → t ≤ 1 → log (q:ℝ) ≤ K*H N → log (p:ℝ) ≤ K*H N →
    let X := outer d N q h v t/(p:ℝ)
    let y := alphabet dc Yc N
    4 * exp (-H N) ≤ SmoothRatios.Ψ y X / X ∧
      (1/2:ℝ)*exp (-(((1/d+d*W)/(3*Yc)+ε)*H N)) ≤ SmoothRatios.Ψ y X / X := by
  let d := degreeRate B
  have Bp : 0 < B := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0 < d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le width
  have yp := Bp.trans_le cut
  have loss : (1/d+d*W)/(3*Yc)+ε ≤ 97/100 := by
    rw [show (1/d+d*W)/(3*Yc)=(1/d+d*W)/Yc/3 by ring]
    linarith only [uUpper,small]
  filter_upwards [
    AuxiliaryCroppedDensity.endpointDensity rh d W dc Yc K 0 ε dp wp cutDegree yp le_rfl positive,
    RetimedWideScalarBoxCm.geometry lo hi width cut cutDegree uLower uUpper spectralMargin K,
    timeTop.eventually_ge_atTop 1000, eventually_gt_atTop (0:ℕ)]
    with N floorDensity geometry big Np
  intro q h v p t d' qp pp hp hL hU vL vU t0 t1 qcap pcap X y
  obtain ⟨Xp,_,_,_,_,_,_,_,_,long⟩ := geometry q h v p t qp pp hp hL hU vL vU t0 t1 qcap pcap
  change 0 < X at Xp
  change 2 ≤ (X/(8*(N.size:ℝ)^11))/(h:ℝ) at long
  have h1 : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hp
  have n1 : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr Np)
  have power : (1:ℝ) ≤ (N.size:ℝ)^11 := one_le_pow₀ n1
  have den : 0 < 8*(N.size:ℝ)^11 := by positivity
  have X2 : 2 ≤ X := by
    have Tlong := (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp long
    have Ttwo : 2 ≤ X/(8*(N.size:ℝ)^11) := by linarith only [Tlong,h1]
    have cap := (le_div_iff₀ den).mp Ttwo
    linarith only [cap,power]
  obtain ⟨flPos, floorHit⟩ := floorDensity q h v p t X qp pp hp hL hU vL vU t0 t1 qcap pcap
    (by simpa only [rpow_zero, mul_one] using (div_le_self Xp.le (by norm_num : (1:ℝ)≤2))) le_rfl
  have Ψeq : SmoothRatios.Ψ y (⌊X⌋₊:ℝ) = SmoothRatios.Ψ y X := by
    simp only [SmoothRatios.Ψ,Nat.floor_natCast]
  have half : X/2 ≤ (⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,X2]
  have paid := (le_div_iff₀ (Nat.cast_pos.mpr flPos)).mp floorHit
  have H0 : 0 ≤ H N := by linarith only [big]
  have log8 : log (8:ℝ) ≤ 7 := by
    have raw := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    norm_num at raw
    exact raw
  have lower : 8*exp (-H N) ≤ exp (-(((1/d+d*W)/(3*Yc)+ε)*H N)) := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_mul (by norm_num) (exp_ne_zero _), log_exp, log_exp]
    linarith only [log8,big,mul_le_mul_of_nonneg_right loss H0]
  have paid' := mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℝ) ⌊X⌋₊)
  have paid'' := mul_le_mul_of_nonneg_left half (by positivity : 0 ≤ 8*exp (-H N))
  constructor
  · apply (le_div_iff₀ Xp).mpr
    have join := paid''.trans (paid'.trans paid)
    rwa [Ψeq, show 8*exp (-H N)*(X/2)=4*exp (-H N)*X by ring] at join
  · apply (le_div_iff₀ Xp).mpr
    have join := (mul_le_mul_of_nonneg_left half (exp_pos (-(((1/d+d*W)/(3*Yc)+ε)*H N))).le).trans paid
    rwa [Ψeq, show exp (-(((1/d+d*W)/(3*Yc)+ε)*H N))*(X/2) =
      (1/2:ℝ)*exp (-(((1/d+d*W)/(3*Yc)+ε)*H N))*X by ring] at join

end RetimedWideScalarDensityCm

#print axioms RetimedWideScalarDensityCm.density
