/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideSourceChildEnergyCm
public import RetimedWideOctaveWeightCm
public import WideRelativeCarrierPriceCm
public import RetimedWidePaidOctaveCm
public import RetimedWideCarrierCm
public import Batteries.Tactic.OpenPrivate
import all RetimedWideCarrierCm

@[expose] public section

/-! The reached source tag has a paid marked-child second moment
using the same anchor and the ordinary projection. -/
noncomputable section
namespace RetimedWidePaidSourceChildCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryTaggedPopulation (reference)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open RetimedWideGeometryCm (degreeRate rationalCap rationalLoss)
open FifthOwnRationalPopulation (timeTop)
open RetimedWideOctaveAnchorCm (density)
open private loss_bound from RetimedWideCarrierCm
open scoped Classical BigOperators Topology

set_option maxRecDepth 24000
set_option maxHeartbeats 9600000

def threshold (d W : ℝ) (N p e : ℕ) : ℝ :=
  density d W N 1 e*
    reference 1 p (alphabet d rationalCap N) (height d N) (alphabet d W N)/(4*exp 4)

def weight (d W : ℝ) (N p e : ℕ) : ℝ := 4/threshold d W N p e

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K dr T ε : ℝ} (lo : 95/100≤β) (hi : β≤24/25)
    (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K)
    (drp : 0<dr) (tp : 0<T) (eps : 0<ε) (epsHi : ε≤1/10000)
    (margin : numerator β W/(3*Yc)+rationalLoss β≤β-ε) (width : β+ε≤2*W-Yc-T) :
    ∀ᶠ N : ℕ in atTop,∀ n q p : ℕ, [Fact q.Prime] →
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let e := bits dc Yc N
      let Y := alphabet dc Yc N
      n+2=degree d N → 2<q → alphabet d (9/10) N≤q → q≤Y →
      0<p → N.Coprime p → p.Coprime q → p≤alphabet dr T N → q≤alphabet dr T N →
      log (q:ℝ)≤K*H N → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size),
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := base.form
      0<threshold d W N p e ∧
      (∀ Q∈fieldPrimes M,∀ r∈offsets M,
        let S := AuxiliaryTaggedPoints.points 1 p y M V Q r 0
        reference 1 p y M V/2≤S.card →
        threshold d W N p e≤∑v∈S,ref (.ordinary (e:=e))
          ⌊AuxiliaryPointDensity.radius d N 1 Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs) ∧
      markedMean u M f (fun Q r (s : ZMod q) xs=>
        (weight d W N p e*
          RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
            (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0 q s.val)^2)≤
          (((D N)^(100:ℝ))/(q:ℝ))^2 := by
  let δ := degreeRate β
  let ζ := ε/8
  have ζp : 0<ζ := by unfold ζ; positivity
  have bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have wp := bp.trans_le geom.wide
  have yp := bp.trans_le geom.cutoff
  have ap : 0<rationalCap := by norm_num [rationalCap]
  have loss : 1/δ/(3*rationalCap)=rationalLoss β := by
    unfold δ rationalLoss
    rw [div_div]
    congr 1
    ring
  have lossCap := loss_bound lo
  rw [loss] at lossCap
  have room : 1/δ/(3*rationalCap)+ζ/2<9/10 := by
    rw [loss]
    dsimp only [ζ]
    linarith only [lossCap,epsHi]
  have relative := WideRelativeCarrierPriceCm.reference_price rh (d:=δ) (W:=W) (dA:=δ) (A:=rationalCap)
    (dP:=dr) (P:=T) (dQ:=δ) (Q:=9/10) dp wp dp ap drp tp dp (by norm_num) ζp room
  filter_upwards [relative,RetimedWideOctaveAnchorCm.compare rh lo hi geom cutDegree cap,
    RetimedWideOctaveWeightCm.anchor_floor rh lo geom cutDegree cap ζp,
    RetimedWideRationalRatioCm.actual rh lo wp drp tp,
    RetimedWideSourceChildEnergyCm.marked rh grh lo hi geom cutDegree cap drp tp eps,
    RetimedWideOctaveWeightCm.price,
    (alphabetScale dr T drp tp).eventually (Iio_mem_nhds (lt_add_of_pos_right T ζp)),
    (alphabetScale δ W dp wp).eventually (Ioi_mem_nhds (sub_lt_self W ζp)),
    (alphabetScale dc Yc cutDegree yp).eventually (Ioo_mem_nhds
      (show (1/2:ℝ)<Yc by linarith only [lo,geom.cutoff]) (lt_add_of_pos_right Yc ζp)),
    (alphabetScale δ (9/10) dp (by norm_num)).eventually
      (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<9/10)),
    timeTop.eventually_gt_atTop 0,IntegerInputScales.geometry] with
    N relative anchor lower ratio energy price pHigh Vlow Yrange Qlower Hpos globalGeom
  intro n q p inst d M V y e Y deg qtwo qbase qY pp tag cop pcap qcap qLog rough F mon irr degreeF base large u f
  let _ : Fact q.Prime := inst
  have pr := inst.out
  let _ : NeZero q := ⟨pr.ne_zero⟩
  let ρ := density d W N 1 e
  let m := reference q p y M V
  let m0 := reference 1 p y M V
  let b := exp (4+96*L N)*ρ
  let C := 16*exp 4/(m0*ρ)
  have Ypos : 0<(Y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have PLog : log (1:ℝ)≤K*H N := by rw [log_one]; exact mul_nonneg cap Hpos.le
  have ρfloor : exp (-((numerator β W/(3*Yc)+ζ)*H N))≤ρ := lower 1 (by decide) (by simpa only [Nat.cast_one] using PLog)
  have ρp := (exp_pos _).trans_le ρfloor
  have bp : 0<b := mul_pos (exp_pos _) ρp
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vol : (V:ℝ)^2/((p:ℝ)*q)*exp (-((rationalLoss β+ζ)*H N))≤ m := by
    have v := relative q p pp pcap (Or.inr ⟨pr,qbase⟩)
    rw [loss] at v
    simpa only [Nat.cast_one,one_mul] using v
  have mPos := (mul_pos (div_pos (sq_pos_of_pos Vpos) (mul_pos (Nat.cast_pos.mpr pp) qR)) (exp_pos _)).trans_le vol
  have qL : (1/2:ℝ)*H N≤log (q:ℝ) :=
    ((lt_div_iff₀ Hpos).mp Qlower).le.trans
      (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr qbase))
  have qU : log (q:ℝ)≤(Yc+ζ)*H N :=
    (log_le_log qR (Nat.cast_le.mpr qY)).trans ((div_lt_iff₀ Hpos).mp Yrange.2).le
  have volLower : exp ((2*W-Yc-T-4*ζ)*H N)≤(V:ℝ)^2/((p:ℝ)*q) := by
    apply (log_le_log_iff (exp_pos _) (div_pos (sq_pos_of_pos Vpos) (mul_pos (Nat.cast_pos.mpr pp) qR))).mp
    rw [log_exp,log_div (pow_pos Vpos 2).ne' (mul_pos (Nat.cast_pos.mpr pp) qR).ne',
      log_mul (Nat.cast_pos.mpr pp).ne' qR.ne',log_pow]
    have v := (lt_div_iff₀ Hpos).mp Vlow
    push_cast
    have pU := (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pcap)).trans
      ((div_lt_iff₀ Hpos).mp pHigh).le
    linarith only [qU,pU,v]
  have mexp : exp ((2*W-Yc-T-rationalLoss β-5*ζ)*H N)≤ m := by
    have paid := (mul_le_mul_of_nonneg_right volLower (exp_pos _).le).trans vol
    rw [←exp_add] at paid
    exact (show exp ((2*W-Yc-T-rationalLoss β-5*ζ)*H N)=_ by congr 1; ring).le.trans paid
  have mLow : exp ((1/2:ℝ)*H N)≤ m := by
    have coef : (1/2:ℝ)≤2*W-Yc-T-rationalLoss β-5*ζ := by
      have l := loss_bound lo
      rw [loss] at l
      dsimp only [ζ]
      linarith only [width,l,lo,eps]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coef Hpos.le)).trans mexp
  have scale : exp (ε*H N)≤b*m := by
    have c : ε≤2*W-Yc-T-rationalLoss β-5*ζ-(numerator β W/(3*Yc)+ζ) := by
      dsimp only [ζ]
      linarith only [width,margin,eps]
    have paid := mul_le_mul mexp ρfloor (exp_pos _).le mPos.le
    rw [←exp_add] at paid
    have exponentPaid : ε*H N≤(2*W-Yc-T-rationalLoss β-5*ζ)*H N + -((numerator β W/(3*Yc)+ζ)*H N) := by
      linarith only [mul_le_mul_of_nonneg_right c Hpos.le]
    have a : exp (ε*H N)≤ m*ρ := (exp_le_exp.mpr exponentPaid).trans paid
    exact a.trans (by
      unfold b
      have f : 1≤exp (4+96*L N) := by
        apply one_le_exp
        have L0 : 0≤L N := log_nonneg (by linarith only [globalGeom.1])
        linarith only [L0]
      have h := le_mul_of_one_le_left ρp.le f
      exact (mul_comm m ρ).le.trans (mul_le_mul_of_nonneg_right h mPos.le))
  have compare_q := ratio q p pp pcap pr qL
  have m0p : 0 < m0 := (mul_pos qR mPos).trans_le compare_q.2
  have C0 : 0≤C := div_nonneg (by positivity) (mul_pos m0p ρp).le
  have geometry {z : ℕ} (z0 : 0<z) (zLog : log (z:ℝ)≤K*H N) (zHi : z≤Y)
      (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (s : ZMod z) (v : ℕ×ℕ) (hv : v∈AuxiliaryTaggedPoints.points z p y M V Q r s) :
      let d₀ := FixedContentBand.dens e ⌊AuxiliaryPointDensity.radius d N z Q r v⌋₊ 1
      d₀≤b ∧ ρ≤(2*exp 4)*d₀ := by
    have vv : PointData z (max y p) M V Q r s v := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
    have lo : 1≤z*1 := by simpa only [mul_one] using (Nat.succ_le_of_lt z0)
    have hi : z*1≤2*1*Y := by
      rw [mul_one,mul_one]
      exact zHi.trans (Nat.le_mul_of_pos_left Y (by decide : 0<2))
    have h := anchor 1 z (FifthSourceUnit.step Q r v).natAbs v.2 1 ((v.1:ℝ)/v.2) (by decide) z0
      (Int.natAbs_pos.mpr (stepPositive vv).ne') (by decide) (AuxiliaryOriginalPair.stepLower vv)
      (by exact_mod_cast stepBound vv) bL (denominatorLe vv.denominator) t0 (t1.trans (by norm_num))
      (by simpa only [Nat.cast_one] using PLog) zLog
      lo hi
    exact ⟨h.2.1,h.2.2⟩
  have τpos : 0<threshold d W N p e := by unfold threshold; positivity
  refine ⟨τpos,?_,?_⟩
  · intro Q hQ r hr S half
    have v (z : ℕ×ℕ) (hz : z∈S) : ρ/(2*exp 4)≤
        ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N 1 Q r z⌋₊ (FifthSourceUnit.step Q r z).natAbs := by
      have s := (geometry (by decide : 0<(1:ℕ)) (by simpa only [Nat.cast_one] using PLog) (Nat.pow_pos (by decide))
        Q hQ r hr 0 z hz).2
      exact (div_le_iff₀ (mul_pos (by norm_num) (exp_pos _))).mpr
        (s.trans_eq (mul_comm _ _))
    have sum := sum_le_sum (s:=S) v
    rw [sum_const,nsmul_eq_mul] at sum
    have low := mul_le_mul_of_nonneg_right half (div_nonneg ρp.le (show (0:ℝ)≤2*exp 4 by positivity))
    exact (show threshold d W N p e=reference 1 p y M V/2*(ρ/(2*exp 4)) by unfold threshold; ring).le.trans
      (low.trans sum)
  · have envelope (Q : ℕ) (hq : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
        (s : ZMod q) (_ : admissible q Q r s) (z : ℕ×ℕ) (hz : z∈AuxiliaryTaggedPoints.points q p y M V Q r s) :
      ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N q Q r z⌋₊ (FifthSourceUnit.step Q r z).natAbs≤b :=
        (geometry pr.pos qLog qY Q hq r hr s z hz).1
    have square := energy n q p deg qtwo pp cop tag pcap qcap qL qLog rough F mon irr degreeF base large b bp mLow scale envelope
    let J := fun Q r (s : ZMod q) xs =>
      RetimedWideChildExchangeCm.incidence (Q:=Q) (r:=r) (f Q r) xs
        (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0 q s.val
    let U := fun Q r (s : ZMod q) xs => RetimedWideOctaveLoadCm.count p y M V Q r (f Q r) s xs (.ordinary (e:=e))
    let w := weight d W N p e
    have w0 : 0≤w := div_nonneg (by norm_num) τpos.le
    have markedSquare := orderedOnMarks (q:=q) u M f (fun Q r s xs=>(w*J Q r s xs)^2)
      (fun Q r s xs=>w^2*(U Q r s xs)^2) (by
        intro Q _ r _ s xs mark
        have direct := AuxiliaryActualIncidence.sourceBound (p:=p) (y:=y) (M:=M) (V:=V) (e:=e)
          (f Q r) xs s mark.1 (fun _=>True)
        have same : (2^e:ℕ)=Y := rfl
        have h : J Q r s xs≤U Q r s xs := by
          unfold J U RetimedWideOctaveLoadCm.count RetimedWideChildExchangeCm.incidence
          conv_lhs => rw [←same]
          simpa only [Finset.filter_true] using direct
        exact (pow_le_pow_left₀ (mul_nonneg w0 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left h w0) 2).trans_eq
          (by ring))
    rw [scaleOnMarks] at markedSquare
    have scaled := markedSquare.trans ((mul_le_mul_of_nonneg_left square (sq_nonneg w)).trans_eq
      (by ring : w^2*(125*(b*m))^2=(w*125*(b*m))^2))
    have finalPrice : w*125*(b*m)≤(D N)^(100:ℝ)/q := by
      apply (le_div_iff₀ qR).mpr
      have eq : w*125*(b*m)*q=(125*16*exp 8*exp (96*L N))*(q*m/m0) := by
        unfold w weight threshold b
        change (4/(ρ*m0/(4*exp 4)))*125*(exp (4+96*L N)*ρ*m)*q=_
        rw [exp_add,show exp 8=exp 4*exp 4 by rw [←exp_add]; norm_num]
        field_simp [ρp.ne',m0p.ne']
        ring
      rw [eq]
      have ratio := ((div_le_one m0p).mpr compare_q.2)
      have main := mul_le_of_le_one_right (by positivity : 0≤125*16*exp 8*exp (96*L N)) ratio
      exact main.trans ((show 125*16*exp 8*exp (96*L N)≤125*64*exp 8*exp (96*L N) by
        nlinarith only [mul_nonneg (exp_pos 8).le (exp_pos (96*L N)).le]).trans price)
    exact scaled.trans (pow_le_pow_left₀ (by positivity) finalPrice 2)

end RetimedWidePaidSourceChildCm

#print axioms RetimedWidePaidSourceChildCm.field
