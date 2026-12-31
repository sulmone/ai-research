/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedNearRows
public import Wave3GPhysicalPairLaw
public import Wave3GAncestorNear
public import AuxiliaryActualRootLaw
import all AuxiliaryActualRootLaw

@[expose] public section

noncomputable section
namespace Wave3GProjectedNearLaw

open Finset Real Filter IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale)
open GaussianFibres GaussianSlice GaussianMarginals GaussianPair
open PhysicalPointTest Wave3GProjectedGridIntegral
open scoped Classical Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

/-- Genuine positive smooth-score pair bound on the exact type of
projected grid, including its possibly narrow conditional row. -/
theorem positive (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (e k h h' : ℕ) (_ : 0<k) (x : Coordinate k (h*k))
      (y : Coordinate k (h'*k)) (ρ τ : ℝ),
    let R := (N.size:ℝ)
    let X := 8*R^11*x.width
    let X' := 8*R^11*y.width
    let Y := levelY e
    let d := ref (.ordinary (e:=e)) ⌊X⌋₊ h
    let d' := ref (.ordinary (e:=e)) ⌊X'⌋₊ h'
    let P := (D N)^(300000:ℝ)
    let A := (2*R+3)*(5*P+1)+1
    0<h → h≤N → 0<h' → h'≤N → k≤N → 0<τ → τ≤1 → |ρ|≤1 →
    13≤⌊X⌋₊ → 13≤⌊X'⌋₊ → (1/2:ℝ)*H N≤Y → 2*Y≤workScale N →
    exp (-H N)≤d → exp (-H N)≤d' →
    rootScale N≤10*FixedContentBand.index e ⌊X⌋₊ 1 → FixedContentBand.index e ⌊X⌋₊ 1≤3*rootScale N →
    rootScale N≤10*FixedContentBand.index e ⌊X'⌋₊ 1 → FixedContentBand.index e ⌊X'⌋₊ 1≤3*rootScale N →
    log (k:ℝ)≤10*Y → log ((k:ℝ)/τ)≤32*Y →
    |x.center|≤X/2 → |y.center|≤X'/2 →
    (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ) →
    (workScale N+rootScale N*Y)/10≤15*log X'-33*log (((h'*k:ℕ):ℝ)/τ) →
    (∀j,h.Coprime (x.origin j).natAbs) → (∀j,h'.Coprime (y.origin j).natAbs) →
    thetaError (1*x.width/(h*k:ℕ))≤1/2 → thetaError (τ*y.width/(h'*k:ℕ))≤1/2 →
    FibreWeights.mean (fun j : Tag k => joint (x.axis j.1) (y.axis j.1) ρ τ j.2)
      (fun j => (test (.ordinary (e:=e))).read (x.origin j.1+((h*k:ℕ):ℤ)*j.2.1).natAbs*
        (test (.ordinary (e:=e))).read (y.origin j.1+((h'*k:ℕ):ℤ)*j.2.2).natAbs)≤
      4*A^2*d*d'+exp (-(100*H N))/2 := by
  filter_upwards [Wave3GProjectedNearRows.row rh grh,AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    InputDegreeScale.sizeTop.eventually_ge_atTop 128,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 1,geometry]
    with N rows time large H1 geo
  intro e k h h' kp x y ρ τ R X X' Y d d' P A hp hN hp' hN' kN τp τ1 ρ1 Xbig Xbig'
    Ylo Yhi dL dR lowL hiL lowR hiR klog ξlog centerL centerR spectralL spectralR xUnit yUnit ax ay
  let o : Request e := .ordinary
  have R128 : 128≤R := Nat.cast_le.mpr large
  have R0 : 0≤R := Nat.cast_nonneg _
  have Rp := (by norm_num : (0:ℝ)<128).trans_le R128
  have positive d (h : exp (-H N)≤d) : 0≤d := (exp_pos _).le.trans h
  have zL := positive d dL
  have zR := positive d' dR
  have P0 : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
  let B := (2*R+3)*(5*P+1)
  have B0 : 0≤B := by dsimp only [B];positivity
  let f (j : Fin k) (i : ℤ) := (test o).read (x.origin j+((h*k:ℕ):ℤ)*i).natAbs
  let g (j : Fin k) (i : ℤ) := (test o).read (y.origin j+((h'*k:ℕ):ℤ)*i).natAbs
  have xCover : |x.center|≤X/2+R*x.width := centerL.trans
    (le_add_of_nonneg_right (mul_nonneg R0 x.widthPos.le))
  have outer (j : Fin k) :
      let Xmesh := (x.axis j).mesh 1 zero_lt_one (show thetaError (1*(x.axis j).width/(x.axis j).step)≤1/2 from ax)
      ∑i∈Xmesh.central (x.axis j).center R,f j i≤Xmesh.scale*(B*d) := by
    intro Xmesh
    have row := rows h k e x.width τ 1 x.center (x.origin j) Xmesh hp hN kp kN
      x.widthPos τp τ1 le_rfl (xUnit j) rfl rfl rfl Xbig Ylo Yhi dL lowL hiL klog ξlog xCover spectralL
    exact row
  have inner (j : Fin k) :
      let Xmesh := (x.axis j).mesh 1 zero_lt_one (show thetaError (1*(x.axis j).width/(x.axis j).step)≤1/2 from ax)
      let Ymesh := (y.axis j).mesh τ τp (show thetaError (τ*(y.axis j).width/(y.axis j).step)≤1/2 from ay)
      ∀i∈Xmesh.central (x.axis j).center R,
        ∑i'∈Ymesh.central (centre (x.axis j) (y.axis j) ρ i) R,g j i'≤Ymesh.scale*(B*d') := by
    intro Xmesh Ymesh i mi
    have kept := (windowIff Xmesh.step_pos i).mp mi
    have read : |coord (x.axis j) i|≤R := by
      unfold coord
      rw [abs_div,abs_of_pos (x.axis j).wp]
      apply (div_le_iff₀ (x.axis j).wp).mpr
      simpa only [Xmesh,Axis.mesh,one_mul] using kept
    have scale := mul_le_mul ρ1 read (abs_nonneg _) zero_le_one
    have cover : |centre (x.axis j) (y.axis j) ρ i|≤X'/2+R*y.width := by
      apply (abs_add_le _ _).trans
      change |y.center|+|ρ*y.width*coord (x.axis j) i|≤_
      rw [abs_mul,abs_mul,abs_of_pos y.widthPos]
      have z := mul_le_mul_of_nonneg_right scale y.widthPos.le
      nlinarith only [centerR,z]
    have row := rows h' k e y.width τ τ (centre (x.axis j) (y.axis j) ρ i) (y.origin j)
      Ymesh hp' hN' kp kN y.widthPos τp le_rfl τ1 (yUnit j) rfl rfl rfl Xbig' Ylo Yhi dR lowR hiR klog ξlog
      cover spectralR
    exact row
  let _ : Nonempty (Fin k) := ⟨⟨0,kp⟩⟩
  have model := Wave3GAncestorNear.positive_grid (fun j => x.axis j) (fun j => y.axis j) ρ τ τp R
    (B*d) (B*d') R0 (mul_nonneg B0 zL) (mul_nonneg B0 zR) (fun _ => ax) (fun _ => ay)
    f g (fun _ _ => (test o).unit _) (fun _ _ => (test o).unit _) outer inner
  have HR : H N≤R := by
    have w : H N≤sqrt R := by simpa only [one_mul] using time
    have r1 : 1≤R := by linarith only [R128]
    exact w.trans ((sqrt_le_iff.mpr ⟨R0,le_self_pow₀ r1 (by decide : (2:ℕ)≠0)⟩))
  have paid : tail R≤exp (-(110*H N)) := by
    apply exp_le_exp.mpr
    have a := mul_le_mul_of_nonneg_right R128 R0
    have pi := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg R)
    nlinarith only [a,pi,HR,R0]
  have plain : 4*tail R≤exp (-H N) := by
    apply (mul_le_mul_of_nonneg_left paid (by norm_num)).trans
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
    linarith only [H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have tol : 32*tail R≤exp (-(100*H N))/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [mul_assoc,mul_comm (tail R),←mul_assoc,show (32:ℝ)*2=64 by norm_num]
    apply (mul_le_mul_of_nonneg_left paid (by norm_num)).trans
    rw [←exp_log (by norm_num : (0:ℝ)<64),←exp_add,exp_le_exp]
    have lg : log 64≤6 := by
      rw [show (64:ℝ)=2^6 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [lg,H1]
  have pL : B*d+4*tail R≤A*d := by
    have n := plain.trans dL
    dsimp only [A,B]
    nlinarith only [n]
  have pR : B*d'+4*tail R≤A*d' := by
    have n := plain.trans dR
    dsimp only [A,B]
    nlinarith only [n]
  have a0 : 0≤A := by dsimp only [A];positivity
  have both := mul_le_mul pL pR (add_nonneg (mul_nonneg B0 zR) (mul_nonneg (by norm_num) (exp_pos _).le))
    (mul_nonneg a0 zL)
  refine model.trans ?_
  calc
    _ ≤ 4*((A*d)*(A*d')+8*tail R) :=
      mul_le_mul_of_nonneg_left (add_le_add both le_rfl) (by norm_num)
    _ = 4*A^2*d*d'+32*tail R := by ring
    _ ≤ _ := add_le_add le_rfl tol

/-- The near-pair row prefactor is a fixed polynomial at the printed
input scale, which may be charged before averaging the close slopes. -/
theorem coefficient_price : ∀ᶠ N : ℕ in atTop,
    let R := (N.size:ℝ)
    let P := (D N)^(300000:ℝ)
    let A := (2*R+3)*(5*P+1)+1
    4*A^2≤(D N)^(600014:ℝ) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,geometry,Dtop.eventually_ge_atTop 100]
    with N size geo big
  intro R P A
  let d := D N
  have d1 : 1≤d := geo.1
  have dp := zero_lt_one.trans_le d1
  have d2 : 2≤d := (by norm_num : (2:ℝ)≤100).trans big
  have LL : L N≤2*log d := by
    change log (2*d)≤_
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) d2]
  have m6 : R≤d^6 := by
    apply size.trans
    rw [←rpow_natCast,rpow_def_of_pos dp]
    exact exp_le_exp.mpr (by norm_num only [Nat.cast_ofNat];linarith only [LL])
  have d6 : 1≤d^6 := one_le_pow₀ d1
  have P1 : 1≤P := one_le_rpow d1 (by norm_num)
  have temp : A≤31*d^(300006:ℝ) := by
    have a : 2*R+3≤5*d^6 := by linarith only [m6,d6]
    have a0 : 0≤2*R+3 := by dsimp only [R];positivity
    have b : 5*P+1≤6*P := by linarith only [P1]
    have b0 : 0≤5*P+1 := by linarith only [P1]
    have p := mul_le_mul a b b0 (by positivity)
    have base : 1≤d^(300006:ℝ) := one_le_rpow d1 (by norm_num)
    have e : d^6*P=d^(300006:ℝ) := by
      dsimp only [P,d]
      rw [←rpow_natCast,←rpow_add dp]
      congr 1
      norm_num
    have p' : (2*R+3)*(5*P+1)≤30*d^(300006:ℝ) :=
      p.trans_eq ((by ring : (5*d^6)*(6*P)=30*(d^6*P)).trans (congrArg (fun a : ℝ => 30*a) e))
    dsimp only [A]
    linarith only [p',base]
  have A0 : 0≤A := by dsimp only [A,R]; positivity
  have e : (d^(300006:ℝ))^2=d^(600012:ℝ) := by
    rw [←rpow_natCast,←rpow_mul dp.le]
    congr 1
    norm_num
  have c : (3844:ℝ)≤d^2 :=
    (by norm_num : (3844:ℝ)≤100^2).trans (pow_le_pow_left₀ (by norm_num) big 2)
  calc
    _ ≤ 4*(31*d^(300006:ℝ))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A0 temp 2) (by norm_num)
    _ = 3844*d^(600012:ℝ) := by rw [mul_pow,e];ring
    _ ≤ d^2*d^(600012:ℝ) := mul_le_mul_of_nonneg_right c (rpow_nonneg dp.le _)
    _ = _ := by rw [←rpow_natCast,←rpow_add dp];congr 1;norm_num

end Wave3GProjectedNearLaw

#print axioms Wave3GProjectedNearLaw.positive
#print axioms Wave3GProjectedNearLaw.coefficient_price
