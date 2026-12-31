/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPeelingPlane
public import Link23AsymptoticClosure
public import OriginalWeightedExcess
import all OriginalWeightedExcess

@[expose] public section

noncomputable section
namespace Wave3GPairRates

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop floorExpLog)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open scoped Topology Classical

/-- Two-sided reference-density exponents at the actual rounded
axis endpoints. This controls the coefficient of the positive pair
bound, independently of any Gaussian lower moment. -/
theorem referenceRate (rh : RiemannHypothesis) {κ W a cap ε : ℝ}
    (κ0 : 0<κ) (W0 : 0<W) (a0 : 0<a) (cap0 : 0<cap) (eps : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (v : AuxiliaryOuterReferences.Site (height κ N) (alphabet κ W N)),
      0<q → q≤alphabet κ cap N →
      let r := (1/κ+κ*W)/(3*a)
      let d := FixedContentBand.dens (bits κ a N) ⌊outer κ N q v.h v.b v.t⌋₊ 1
      exp (-((r+ε)*H N))≤d ∧ d≤exp (-((r-ε)*H N)) := by
  let α := 1/κ+κ*W
  let lo N := center κ W N-cost κ (cap+1) N-log 2
  let hi N := center κ W N+cost κ (cap+1) N
  have α0 : 0<α := add_pos (one_div_pos.mpr κ0) (mul_pos κ0 W0)
  have l0 := (workTop.inv_tendsto_atTop.const_mul (log 2))
  simp only [mul_zero] at l0
  have low : Tendsto (fun N => lo N/workScale N) atTop (𝓝 α) := by
    have s := ((centerScale κ W κ0 W0).sub (costScale κ (cap+1) κ0)).sub l0
    simp only [sub_zero] at s
    exact s.congr fun N => by simp [lo,sub_div]; ring
  have high : Tendsto (fun N => hi N/workScale N) atTop (𝓝 α) := by
    have s := (centerScale κ W κ0 W0).add (costScale κ (cap+1) κ0)
    simp only [add_zero] at s
    exact s.congr fun N => by simp [hi,add_div]
  have raw := Link23AsymptoticClosure.uniform_residual_prefix rh α0 a0 eps lo hi (bits κ a)
    low high (alphabetScale κ a κ0 a0)
  filter_upwards [raw,low.eventually (lt_mem_nhds α0),
    workTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop 0,
    AuxiliaryPointDensity.cap κ cap κ0 cap0,
    eventually_gt_atTop (0:ℕ),(AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0]
    with N rate big Wp H0 caps Np Mp
  intro q v qp qCap r d
  have pCost : log ((1:ℕ):ℝ)≤(cap+1)*H N := by
    simpa only [Nat.cast_one,log_one] using mul_nonneg (by linarith only [cap0] : 0≤cap+1) H0
  obtain ⟨xp,debt⟩ := AuxiliaryPrintedEndpoint.endpoint Np Mp qp (by decide : 0<(1:ℕ)) v.pos v.low
    (by exact_mod_cast v.high) v.left v.right v.t0 v.t1 (caps q qp qCap) pCost
  rw [Nat.cast_one,div_one] at xp debt
  have loPos : 0<lo N := by simpa only [zero_mul] using (lt_div_iff₀ Wp).mp big
  have b1 : log 2≤log (outer κ N q v.h v.b v.t) := by
    dsimp only [lo] at loPos
    linarith only [loPos,(abs_le.mp debt).1]
  obtain ⟨floPos,lowX,highX⟩ := floorExpLog b1
  rw [exp_log xp] at floPos lowX highX
  have bot : lo N≤log (⌊outer κ N q v.h v.b v.t⌋₊:ℕ) := by
    dsimp only [lo]
    linarith only [lowX,(abs_le.mp debt).1]
  have top : log (⌊outer κ N q v.h v.b v.t⌋₊:ℕ)≤hi N := by
    dsimp only [hi]
    linarith only [highX,(abs_le.mp debt).2]
  obtain ⟨dl,du⟩ := rate _ (Nat.cast_pos.mpr floPos) bot top
  simpa only [r,d,FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one,α,neg_mul] using And.intro dl du

/-- The full numeric prefactor in the finite positive pair bound has
zero leading exponent. A separate diagonal factor can use the same
price. -/
theorem prefactor {ε : ℝ} (eps : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      8*(U^2+2)+1≤exp (ε*H N) ∧ 8*(U*(2*(N.size:ℝ)+3)+2)+1≤exp (ε*H N) := by
  filter_upwards [geometry, Dtop.eventually_ge_atTop 100, eventually_gt_atTop (0:ℕ),
    OriginalWeightedExcess.exponentialReserve 0 600010 ε (by norm_num) (by norm_num) eps]
    with N geo D100 np reserve
  intro U
  let R := (N.size:ℝ)
  let S := D N
  let P := S^(300000:ℝ)
  have S1 : 1≤S := geo.1
  have Sp : 0<S := zero_lt_one.trans_le S1
  have S0 := Sp.le
  have Rp : 0≤R := Nat.cast_nonneg _
  have p1 : 1≤P := one_le_rpow S1 (by norm_num)
  have p0 : 0≤P := zero_le_one.trans p1
  have e : log (N:ℝ)=S*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have s := IntegerInputScales.logSize np
  have t := mul_le_mul_of_nonneg_left geo.2.2.2.2 S0
  have Rbound : R≤S^3 := by
    have cube := mul_le_mul_of_nonneg_right (show (3:ℝ)≤S by linarith only [D100]) (sq_nonneg S)
    nlinarith only [e,s,t,cube,S1,sq_nonneg (S-1)]
  have S31 : 31≤S := by linarith only [D100]
  have s3 : 1≤S^3 := one_le_pow₀ S1
  have side : 2*R+3≤5*S^3 := by linarith only [Rbound,s3]
  have other : 5*P+1≤6*P := by linarith only [p1]
  have Up : 1≤U := by
    change 1≤(2*R+3)*(5*P+1)+1
    exact le_add_of_nonneg_left (by positivity)
  have Ub : U≤31*(S^3*P) := by
    have p := mul_le_mul side other (by positivity : 0≤5*P+1) (by positivity : 0≤5*S^3)
    change (2*R+3)*(5*P+1)+1≤31*(S^3*P)
    linarith only [p,one_le_mul_of_one_le_of_one_le s3 p1]
  have Ubig : U≤S^4*P := by
    exact Ub.trans ((mul_le_mul_of_nonneg_right S31 (by positivity : 0≤S^3*P)).trans_eq (by ring))
  have one : 2*R+3≤U := by
    change 2*R+3≤(2*R+3)*(5*P+1)+1
    linarith only [le_mul_of_one_le_right (by linarith only [Rp] : 0≤2*R+3) (by linarith only [p1] : 1≤5*P+1)]
  have bound : 8*(U^2+2)+1≤S^(600010:ℝ) := by
    have u2 : U^2≤(S^4*P)^2 := pow_le_pow_left₀ (zero_le_one.trans Up) Ubig 2
    have low : 1≤U^2 := one_le_pow₀ Up
    have c : 8*(U^2+2)+1≤25*U^2 := by linarith only [low]
    have d := mul_le_mul (show (25:ℝ)≤S by linarith only [D100]) u2 (sq_nonneg _) S0
    apply c.trans (d.trans _)
    rw [show S*(S^4*P)^2=(S^9)*(P^2) by ring]
    dsimp only [P]
    rw [←rpow_natCast,←rpow_natCast,←rpow_mul S0,←rpow_add Sp]
    norm_num only [Nat.cast_ofNat]
    exact rpow_le_rpow_of_exponent_le S1 (by norm_num)
  have paid : S^(600010:ℝ)≤exp (ε*H N) := by
    change exp (-ε*H N)≤S^(-(0*IntegerInputScales.B N+600010)) at reserve
    rw [zero_mul,zero_add,neg_mul,exp_neg,rpow_neg S0,←one_div,←one_div] at reserve
    exact le_of_one_div_le_one_div (exp_pos _) reserve
  refine ⟨bound.trans paid, ?_⟩
  apply le_trans _ (bound.trans paid)
  have m := mul_le_mul_of_nonneg_left one (zero_le_one.trans Up)
  change U*(2*R+3)≤U*U at m
  rw [←pow_two] at m
  linarith only [m]

end Wave3GPairRates

#print axioms Wave3GPairRates.referenceRate
#print axioms Wave3GPairRates.prefactor
