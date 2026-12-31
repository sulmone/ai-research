/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideRadiusSpreadCm
public import RetimedWideReferenceSpreadCm
public import Batteries.Tactic.OpenPrivate
import all RetimedWideRadiusSpreadCm
import all RetimedWideReferenceSpreadCm

@[expose] public section

/-! A fixed reference at the lower edge of a parent octave controls
the reached parent and child-divided smooth references. -/
noncomputable section
namespace RetimedWideOctaveAnchorCm

open Filter Real Finset IntegerInputScales ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Classical Topology
open private site from RetimedWideRadiusSpreadCm
open private scalar from RetimedWideReferenceSpreadCm

set_option maxRecDepth 22000
set_option maxHeartbeats 8600000

def anchor (d W : ℝ) (N P : ℕ) : ℝ :=
  outer d N P (height d N*alphabet d W N) (alphabet d W N) 1

def density (d W : ℝ) (N P e : ℕ) : ℝ :=
  FixedContentBand.dens e ⌊anchor d W N P⌋₊ 1

private theorem row_mono {n : ℕ} {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    ‖EvaluationPlane.row n t‖≤‖EvaluationPlane.row n 1‖ := by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  apply sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [EvaluationPlane.row_apply,EvaluationPlane.row_apply,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg t0 _),one_pow,abs_one]
  exact pow_le_pow_left₀ (pow_nonneg t0 _) (pow_le_one₀ t0 t1) _

theorem compare (rh : RiemannHypothesis) {β W Yc dc K : ℝ}
    (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ P q h b j : ℕ,∀ t : ℝ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      let y := alphabet dc Yc N
      let X := outer d N q h b t
      0<P → 0<q → 0<h → 0<j → (M:ℝ)*(V:ℝ)/8≤h → (h:ℝ)≤(M:ℝ)*V →
      (V:ℝ)/2≤b → b≤V → 0≤t → t≤1 → log (P:ℝ)≤K*H N → log (q:ℝ)≤K*H N →
      P≤q*j → q*j≤2*P*y →
      exp (-H N)≤density d W N P e ∧
      FixedContentBand.dens e ⌊X⌋₊ j≤exp (4+96*L N)*density d W N P e ∧
      density d W N P e≤(2*exp 4)*FixedContentBand.dens e ⌊X⌋₊ j := by
  let δ := degreeRate β
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  obtain ⟨T,compare⟩ := scalar rh
  filter_upwards [RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOrdinaryCroppedSizeCm.endpoint,Wave3GMainFloorCalibration.radialFromIndices 2 T (by norm_num),
    saddleScale 20 1 (by norm_num),(ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop 100,lamTop.eventually_ge_atTop 200,
    timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with
    N axis size radial saddle degreeBound Mpos rootLarge lamLarge Hpos Npos
  intro P q h b j t d M V e y X Pp qp hp jp hL hU bL bU t0 t1 Pcap qcap qj qjY
  let A := anchor d W N P
  let ρ := density d W N P e
  let k := degree d N
  let Y := levelY e
  let J := (⌊X⌋₊:ℝ)/j
  let x := ⌊J⌋₊
  have Vp : 0<V := Nat.pow_pos (by decide)
  have vPos : 0<(V:ℝ) := Nat.cast_pos.mpr Vp
  have bLower : (V:ℝ)/2≤(V:ℝ) := by linarith only [vPos.le]
  have Hupper : ((M*V:ℕ):ℝ)≤(M:ℝ)*V := Nat.cast_mul _ _ |>.le
  have Hlower : (M:ℝ)*(V:ℝ)/8≤((M*V:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact div_le_self (by positivity) (by norm_num)
  obtain ⟨YL,YU,_,A2,_,anchorAxis⟩ :=
    axis P (M*V) V 1 Pp (Nat.mul_pos Mpos Vp) Hlower Hupper bLower le_rfl
      zero_le_one le_rfl Pcap
  obtain ⟨_,_,_,X2,_,_⟩ := axis q h b t qp hp hL hU bL bU t0 t1 qcap
  have Apos : 0<A := zero_lt_two.trans_le A2
  have Xpos : 0<X := zero_lt_two.trans_le X2
  obtain ⟨_,A13,_,iL,iU,baseFloor⟩ := size e 1 A YL A2 anchorAxis
  have root0 : 0<rootScale N := (by norm_num : (0:ℝ)<100).trans_le rootLarge
  have Yp : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le YL
  have yPos : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have jPos : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have qPos : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have PPos : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  let normBase := 8*(N.size:ℝ)^11*(noise N:ℝ)
  have Lpos : 0<normBase := mul_pos
    (mul_pos (by norm_num : (0:ℝ)<8) (pow_pos (Nat.cast_pos.mpr (Nat.size_pos.mpr Npos)) _))
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
  let C := log normBase+log (M:ℝ)+(k:ℝ)*log (V:ℝ)
  have core (q : ℕ) (q0 : 0<(q:ℝ)) :
      log (8*(N.size:ℝ)^11*(noise N:ℝ)/(q:ℝ))=log normBase-log (q:ℝ) :=
    log_div Lpos.ne' q0.ne'
  have aRaw := (site (d:=d) (W:=W) Npos Pp (Nat.mul_pos Mpos Vp) Hlower Hupper bLower le_rfl zero_le_one le_rfl).2
  rw [core P PPos] at aRaw

  have aUpper : log A≤C-log (P:ℝ)+(k:ℝ) := aRaw.trans_eq (by dsimp only [C]; ring)
  have xRaw := (site (d:=d) (W:=W) Npos qp hp hL hU bL bU t0 t1).1
  rw [core q qPos] at xRaw
  have xLower : C-log (q:ℝ)-(3+(k:ℝ))≤log X := xRaw.trans_eq' (by dsimp only [C]; ring)
  have logqj := log_le_log (mul_pos qPos jPos)
    (show (q:ℝ)*j≤2*(P:ℝ)*y by exact_mod_cast qjY)
  rw [log_mul qPos.ne' jPos.ne',log_mul (mul_pos (by norm_num) PPos).ne' yPos.ne',
    log_mul (by norm_num) PPos.ne'] at logqj
  change log (q:ℝ)+log (j:ℝ)≤log 2+log (P:ℝ)+Y at logqj
  have logBound : log A-log (X/(j:ℝ))≤Y+2*(k:ℝ)+4 := by
    rw [log_div Xpos.ne' jPos.ne']
    linarith only [aUpper,xLower,logqj,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have kBound : (k:ℝ)≤2*rootScale N := ((div_lt_iff₀ root0).mp degreeBound).le
  have Ybig : 100*rootScale N≤Y := by
    have s := mul_le_mul_of_nonneg_left lamLarge root0.le
    change (47/50:ℝ)*(rootScale N*lam N)≤Y at YL
    linarith only [s,YL,root0.le]
  have ALog : rootScale N*Y≤10*log A := by
    change rootScale N≤10*(log ((⌊A⌋₊:ℝ)/((1:ℕ):ℝ))/Y) at iL
    rw [Nat.cast_one,div_one,←mul_div_assoc] at iL
    have u := (le_div_iff₀ Yp).mp iL
    have fpos : 0<(⌊A⌋₊:ℝ) := Nat.cast_pos.mpr ((by decide : 0<13).trans_le A13)
    exact u.trans (mul_le_mul_of_nonneg_left (log_le_log fpos (Nat.floor_le Apos.le)) (by norm_num))
  have Xfour : 4≤X/(j:ℝ) := by
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xpos jPos)).mp
    have h := mul_le_mul_of_nonneg_right rootLarge Yp.le
    linarith only [h,ALog,logBound,Ybig,kBound,rootLarge,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have floorX : X/2≤(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,X2]
  have halfJ : (X/(j:ℝ))/2≤J := by
    rw [div_div, mul_comm (j:ℝ),←div_div]
    exact div_le_div_of_nonneg_right floorX jPos.le
  have Jtwo : 2≤J := by linarith only [Xfour,halfJ]
  have halfx : J/2≤(x:ℝ) := by linarith only [Nat.lt_floor_add_one J,Jtwo]
  have xPos : 0<(x:ℝ) := (half_pos (zero_lt_two.trans_le Jtwo)).trans_le halfx
  have xLow : (X/(j:ℝ))/4≤(x:ℝ) := by linarith only [halfJ,halfx]
  have near : A/(2*(y:ℝ)^(2:ℝ))≤(x:ℝ) := by
    have l := log_le_log (div_pos (div_pos Xpos jPos) (by norm_num : (0:ℝ)<4)) xLow
    rw [log_div (div_pos Xpos jPos).ne' (by norm_num)] at l
    have yp2 := rpow_pos_of_pos yPos (2:ℝ)
    apply (log_le_log_iff (div_pos Apos (mul_pos (by norm_num) yp2)) xPos).mp
    rw [log_div Apos.ne' (mul_pos (by norm_num) yp2).ne',log_mul (by norm_num) yp2.ne',log_rpow yPos]
    change log A-(log 2+2*Y)≤log (x:ℝ)
    linarith only [l,logBound,Ybig,kBound,rootLarge,log_nonneg (by norm_num : (1:ℝ)≤2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have Xmax : X/(j:ℝ)≤A := by
    change (normBase*(h:ℝ)*(b:ℝ)^(k-1)*‖EvaluationPlane.row k t‖/(q:ℝ))/(j:ℝ)≤
      normBase*((M*V:ℕ):ℝ)*(V:ℝ)^(k-1)*‖EvaluationPlane.row k 1‖/(P:ℝ)
    rw [div_div]
    have qjR : (P:ℝ)≤(q:ℝ)*j := by exact_mod_cast qj
    have left := mul_le_mul_of_nonneg_left hU Lpos.le
    have powB := pow_le_pow_left₀ (Nat.cast_nonneg b : (0:ℝ)≤b) (Nat.cast_le.mpr bU) (k-1)
    have part := mul_le_mul left powB (by positivity) (by positivity)
    have A0 : 0≤normBase*((M:ℝ)*V)*(V:ℝ)^(k-1) := by positivity
    have many := mul_le_mul part (row_mono (n:=k) t0 t1) (norm_nonneg _) A0
    exact (div_le_div_of_nonneg_right
      (by simpa only [Nat.cast_mul] using many) (mul_nonneg qPos.le jPos.le)).trans
      (div_le_div_of_nonneg_left (by positivity) PPos qjR)
  have far : (x:ℝ)≤A := ((Nat.floor_le (zero_le_two.trans Jtwo)).trans
    (div_le_div_of_nonneg_right (Nat.floor_le Xpos.le) jPos.le)).trans Xmax
  have xx : 0<x := Nat.cast_pos.mp xPos
  have floorOrder : x≤⌊A⌋₊ := Nat.le_floor far
  have prepared := radial e x 1 A Apos xx (by decide) xx YL YU iL iU near far
  let u := FixedContentBand.index e ⌊A⌋₊ 1
  have up : 0<u := by change rootScale N≤10*u at iL; linarith only [root0,iL]
  have work0 : 0≤workScale N := mul_nonneg root0.le Hpos.le
  obtain ⟨bits,_,_,_,_,betaU,_⟩ := saddle e u
    (by change rootScale N≤20*u; linarith only [iL,up])
    (by change u≤20*rootScale N; linarith only [iU,root0.le])
    (by change H N≤20*Y; linarith only [YL,Yp])
    (YU.trans (le_mul_of_one_le_left work0 (by norm_num)))
  have rewrite : u*Y=log ((⌊A⌋₊:ℝ)/((1:ℕ):ℝ)) := div_mul_cancel₀ _ Yp.ne'
  have beta : FixedContentBand.beta e ⌊A⌋₊ 1≤1 := by
    change SmoothRatios.saddle e (u*Y)≤1 at betaU
    rw [rewrite] at betaU
    exact betaU
  have anchorPos : 0<⌊A⌋₊ := (by decide : 0<13).trans_le A13
  have got := compare e ⌊A⌋₊ x 1 (32*(2+1)*L N) bits anchorPos xx prepared beta floorOrder
  have pair : FixedContentBand.dens e ⌊X⌋₊ j≤FixedContentBand.dens e x 1 ∧
      FixedContentBand.dens e x 1≤2*FixedContentBand.dens e ⌊X⌋₊ j := by
    unfold FixedContentBand.dens PhysicalSmoothProjection.density
    simp only [Nat.cast_one,div_one]
    change SmoothRatios.Ψ y J/J≤SmoothRatios.Ψ y (x:ℝ)/x ∧
      SmoothRatios.Ψ y (x:ℝ)/x≤2*(SmoothRatios.Ψ y J/J)
    have equal : SmoothRatios.Ψ y (x:ℝ)=SmoothRatios.Ψ y J := by
      simp only [x,SmoothRatios.Ψ,Nat.floor_natCast]
    have nonnegative : 0≤SmoothRatios.Ψ y J := by unfold SmoothRatios.Ψ; positivity
    rw [equal]
    constructor
    · exact div_le_div_of_nonneg_left nonnegative xPos (Nat.floor_le (zero_le_two.trans Jtwo))
    · rw [←mul_div_assoc]
      apply (div_le_div_iff₀ xPos (zero_lt_two.trans_le Jtwo)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left halfx nonnegative]
  have expEq : (32:ℝ)*(2+1)=96 := by norm_num
  rw [expEq] at got
  exact ⟨baseFloor,pair.1.trans got.1,
    got.2.trans ((mul_le_mul_of_nonneg_left pair.2 (exp_pos _).le).trans_eq (by ring))⟩

end RetimedWideOctaveAnchorCm

#print axioms RetimedWideOctaveAnchorCm.compare
