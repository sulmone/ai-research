/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorAxes
public import Wave3GMainFloorRational
public import Wave3GMainWidenedRoom

@[expose] public section

noncomputable section
namespace Wave3GMainFloorMean

open Filter Real IntegerInputScales FifthOwnRationalPopulation FifthWindowCase FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales TenScreenSchedule Wave3GMainWidenedRoom
open Wave3GPrivateTenMainInputs (base degree)
open Wave3GMainRetimedSite (siteOf radius)
open scoped Classical Topology

set_option maxRecDepth 16700
set_option maxHeartbeats 6600000

/-- The actual last-active Main box has a growing joint reference
at every legitimate marked address through the .97 parent cap. -/
theorem floor (rh : RiemannHypothesis) {B : ℚ}
    (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime],
    n+2=degree N → alphabet delta_10 (47/50) N ≤ q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let V := alphabet delta_10 (searchWidth (B:ℝ)) N
    let y := alphabet delta_10 1000 N
    let e := base N B
    let m := childReference q y M V
    ∀ {s : ZMod q} {v : ℕ×ℕ} (pv : PointData q y M V Q r s v),
    let X := radius B N n q (siteOf pv).h v
    exp ((1/1000:ℝ)*H N) ≤ m*FixedContentBand.dens e ⌊X⌋₊ 1 := by
  let δ := delta_10
  let w := searchWidth (B:ℝ)
  let α := 1/δ+δ*w+Wave3GMainTerminalRoom.mainNoiseRate
  have δp : 0<δ := by norm_num [δ,delta_10]
  have bp : (0:ℝ)<B := (by norm_num [A_10] : 0<A_10).trans_le blo
  have wp : 0<w := by unfold w searchWidth; positivity
  have wLo : (B:ℝ)+9/1000≤w := by unfold w searchWidth; linarith
  have wHi : w≤(B:ℝ)+13/1000 := by unfold w searchWidth; linarith
  have rat := Stage2RelaxedCarrier.relaxed_reference_floor rh
    (d:=δ) (W:=w) (dA:=δ) (A:=1000) (dP:=δ) (P:=1) (dQ:=δ) (Q:=47/50) (Z:=97/100) (ε:=1/1000)
    δp wp δp (by norm_num) δp (by norm_num) δp (by norm_num) (by norm_num) (by norm_num [δ,delta_10])
  filter_upwards [Wave3GMainFloorAxes.axes rh blo bhi wLo wHi (by norm_num : (0:ℝ)≤97/100)
    (alphabet δ w) (alphabetScale δ w δp wp),rat,timeTop.eventually_gt_atTop 0]
    with N ax ref Hp
  intro n q Q r pq deg qMin qCap M V y e m s v pv X
  have qp := (Fact.out : q.Prime).pos
  let point := siteOf pv
  have Vp := (Nat.zero_le _).trans_lt (pv.below.trans_le point.right)
  have d := (ax n q point.h v deg qp point.pos Vp qCap point.low point.high point.left point.right pv.below.le)
  have smooth := d.2.2.2.2.2.2.2.2.2.2.2
  have r := ref q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨Fact.out,qMin⟩)
    (by simpa only [Nat.cast_one,log_one,zero_add] using qCap)
  rw [←Wave3GMainFloorRational.reference (Fact.out : q.Prime)] at r
  have inequality := mul_le_mul r smooth (exp_pos _).le ((exp_pos _).le.trans r)
  refine (show exp ((1/1000:ℝ)*H N)≤_ from ?_).trans inequality
  rw [←exp_add,exp_le_exp]
  have gap := (reserve blo (R:=1000) le_rfl).2.2.1
  have identity : loss B 1000=1/δ/(3*1000)+α/(3*(B:ℝ)) := by
    unfold loss α δ
    rw [div_div,show delta_10*(3*1000)=3*delta_10*1000 by ring]
  rw [identity] at gap
  change (1/1000:ℝ)*H N≤(2*w-97/100-1/δ/(3*1000)-1/1000)*H N-
    (α/(3*(B:ℝ))+1/1000)*H N
  have h := mul_le_mul_of_nonneg_right gap.le Hp.le
  linarith only [h]

end Wave3GMainFloorMean

#print axioms Wave3GMainFloorMean.floor
