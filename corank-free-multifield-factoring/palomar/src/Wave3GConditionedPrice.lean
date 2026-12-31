/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPeelingPlane

@[expose] public section

noncomputable section
namespace Wave3GConditionedPrice

open Filter Real IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open scoped Topology

/-- The leading spectral margin pays both an exponential shrink of the
Gaussian-axis width and an exponential increase of the progression
step. The two costs may come from the exact ancestor fibre and the
determinant needed to see a second bulk value. -/
theorem spectralAfterConditioning {κ width cutoff cap debtRate : ℝ}
    (κ0 : 0<κ) (width0 : 0<width) (cut0 : 0<cutoff) (cut1 : cutoff≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*width-18/κ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → q≤alphabet κ cap N →
      ∀ v : AuxiliaryOuterReferences.Site (height κ N) (alphabet κ width N),
      ∀ widthLoss strideCost : ℝ, 0<widthLoss → 0<strideCost →
        log widthLoss≤debtRate*H N → log strideCost≤debtRate*H N →
        (workScale N+rootScale N*levelY (bits κ cutoff N))/10 ≤
          15*log (outer κ N q v.h v.b v.t/widthLoss)-33*log ((v.h:ℝ)*strideCost) := by
  let α := 1/κ+κ*width
  let y := alphabet κ cutoff
  let V := alphabet κ width
  let M := height κ
  let lo N := (center κ width N-cost κ (cap+1) N)/workScale N-debtRate*(H N/workScale N)
  let hi N := log (M N:ℝ)/workScale N + log (V N:ℝ)/workScale N + debtRate*(H N/workScale N)
  have lossSmall := timeFraction.const_mul debtRate
  rw [mul_zero] at lossSmall
  have low : Tendsto lo atTop (𝓝 α) := by
    have h := ((centerScale κ width κ0 width0).sub (costScale κ (cap+1) κ0)).sub lossSmall
    simp only [sub_zero] at h
    exact h.congr (fun N => by dsimp only [lo]; rw [sub_div])
  have wh := (((heightScale κ κ0).add (AuxiliaryCroppedDensity.cutoffWork κ width κ0 width0)).add lossSmall)
  simp only [add_zero] at wh
  have high : Tendsto hi atTop (𝓝 (1/κ)) := wh
  have yLim := alphabetScale κ cutoff κ0 cut0
  have ledger := ((low.const_mul 15).sub (high.const_mul 33)).sub
    (((tendsto_const_nhds (x:= (1:ℝ))).add yLim).div_const 10)
  have positive : 0 < 15*α-33*(1/κ)-(1+cutoff)/10 := by
    dsimp only [α]
    rw [show 15*(1/κ+κ*width)-33*(1/κ)=15*κ*width-18/κ by ring]
    linarith only [slack,cut1]
  filter_upwards [ledger.eventually (lt_mem_nhds positive),
    AuxiliaryPointDensity.cap κ cap κ0 cap0,
    workTop.eventually_gt_atTop 0, timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ), (AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0]
    with N paid caps Wp Hp Np Mp
  intro q qp qHi v widthLoss strideCost lossPos stridePos widthPay stridePay
  have pLog : log ((1:ℕ):ℝ)≤(cap+1)*H N := by
    simpa only [Nat.cast_one,log_one] using mul_nonneg (by linarith only [cap0] : 0≤cap+1) Hp.le
  obtain ⟨Xpos,Xdist⟩ := endpoint Np Mp qp (by decide : 0<(1:ℕ)) v.pos v.low
    (by exact_mod_cast v.high) v.left v.right v.t0 v.t1 (caps q qp qHi) pLog
  have lower : center κ width N-cost κ (cap+1) N-debtRate*H N≤log (outer κ N q v.h v.b v.t/widthLoss) := by
    rw [Nat.cast_one,div_one] at Xdist Xpos
    rw [log_div Xpos.ne' lossPos.ne']
    linarith only [(abs_le.mp Xdist).1,widthPay]
  have mPos : 0<(M N:ℝ) := Nat.cast_pos.mpr Mp
  have vPos : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hPos : 0<(v.h:ℝ) := Nat.cast_pos.mpr v.pos
  have hUp : log (v.h:ℝ)≤log (M N:ℝ)+log (V N:ℝ) := by
    rw [←log_mul mPos.ne' vPos.ne']
    exact log_le_log hPos (by exact_mod_cast v.high)
  have upper : log ((v.h:ℝ)*strideCost)≤log (M N:ℝ)+log (V N:ℝ)+debtRate*H N := by
    rw [log_mul hPos.ne' stridePos.ne']
    linarith only [hUp,stridePay]
  change 0 < 15*lo N-33*hi N-(1+log (y N:ℝ)/H N)/10 at paid
  have p := mul_lt_mul_of_pos_right paid Wp
  rw [zero_mul] at p
  have Id : (15*lo N-33*hi N-(1+log (y N:ℝ)/H N)/10)*workScale N =
      15*(center κ width N-cost κ (cap+1) N-debtRate*H N)-
        33*(log (M N:ℝ)+log (V N:ℝ)+debtRate*H N)-
        (workScale N+rootScale N*levelY (bits κ cutoff N))/10 := by
    change _ = 15*(center κ width N-cost κ (cap+1) N-debtRate*H N)-
      33*(log (M N:ℝ)+log (V N:ℝ)+debtRate*H N)-(workScale N+rootScale N*log (y N:ℝ))/10
    have hW : workScale N=rootScale N*H N := rfl
    have r0 : 0<rootScale N := pos_of_mul_pos_left (show 0<rootScale N*H N from Wp) Hp.le
    dsimp only [lo,hi]
    rw [hW]
    field_simp [r0.ne',Hp.ne']
  rw [Id] at p
  linarith only [p,lower,upper]

end Wave3GConditionedPrice

#print axioms Wave3GConditionedPrice.spectralAfterConditioning
