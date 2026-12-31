/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctaveEnergyCm
public import RetimedWideOctaveWeightCm
public import WideRelativeCarrierPriceCm
public import RetimedWideCarrierCm
public import Batteries.Tactic.OpenPrivate
import all RetimedWideCarrierCm

@[expose] public section

/-! Paid incoming energy on one exact retimed octave. Its weights are
the clean-loss prices of the reached parent rows. -/
noncomputable section
namespace RetimedWidePaidOctaveCm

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

def threshold (d W : ℝ) (N P e l : ℕ) : ℝ :=
  density d W N P e*
    reference l 1 (alphabet d rationalCap N) (height d N) (alphabet d W N)/(4*exp 4)

def weight (d W : ℝ) (N P e l : ℕ) : ℝ := 4/((l:ℝ)*threshold d W N P e l)

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K dr T ε : ℝ} (lo : 95/100≤β) (hi : β≤24/25)
    (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K)
    (drp : 0<dr) (tp : 0<T) (eps : 0<ε) (epsHi : ε≤1/10000)
    (margin : numerator β W/(3*Yc)+rationalLoss β≤β-ε) (width : β+ε≤2*W-Yc) :
    ∀ᶠ N : ℕ in atTop,∀ n q e₀ P : ℕ, [Fact q.Prime] →
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let e := bits dc Yc N
      let Y := alphabet dc Yc N
      n+2=degree d N → 2<q → alphabet d (9/10) N≤q → q≤Y →
      q≤alphabet dr T N → 2^e₀≤alphabet dr T N →
      log (q:ℝ)≤K*H N → (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
      (∀l : ℕ,0<l → l≤2^e₀ → log (l:ℝ)≤K*H N ∧ log (l:ℝ)≤7*levelY e) →
      Y≤P → 2*P≤2^e₀ →
      ∀ F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size),
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := base.form
      (∀ l∈CompleteBandMoment.band P,0<threshold d W N P e l ∧
        ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀s : ZMod l,
        let S := AuxiliaryTaggedPoints.points l 1 y M V Q r s
        reference l 1 y M V/2≤S.card →
        threshold d W N P e l≤∑v∈S,ref (.ordinary (e:=e))
          ⌊AuxiliaryPointDensity.radius d N l Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs) ∧
      markedMean u M f (fun Q r (s : ZMod q) xs=>
        (RetimedWideOctaveLoadCm.load 1 y M V Y P Q r (f Q r) s xs (weight d W N P e))^2)≤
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
    RetimedWideOctaveEnergyCm.marked rh grh lo hi geom cutDegree cap drp tp
      (by norm_num : (0:ℝ)<1/2) eps,
    RetimedWideOctaveWeightCm.price,
    (alphabetScale δ W dp wp).eventually (Ioi_mem_nhds (sub_lt_self W ζp)),
    (alphabetScale dc Yc cutDegree yp).eventually (Ioo_mem_nhds
      (show (1/2:ℝ)<Yc by linarith only [lo,geom.cutoff]) (lt_add_of_pos_right Yc ζp)),
    (alphabetScale δ (9/10) dp (by norm_num)).eventually
      (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<9/10)),
    timeTop.eventually_gt_atTop 0,IntegerInputScales.geometry] with
    N relative anchor lower ratio energy price Vlow Yrange Qlower Hpos globalGeom
  intro n q e₀ P inst d M V y e Y deg qtwo qbase qY qcap top qLog rough logs YP upper F mon irr degreeF base large u f
  let _ : Fact q.Prime := inst
  have pr := inst.out
  let _ : NeZero q := ⟨pr.ne_zero⟩
  let ρ := density d W N P e
  let m := reference q 1 y M V
  let m0 := reference 1 1 y M V
  let b := exp (4+96*L N)*ρ
  let C := 64*exp 4/(m0*ρ)
  have Ypos : 0<(Y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le YP
  have Pcap : P≤2^e₀ := (Nat.le_mul_of_pos_left P (by decide : 0<2)).trans upper
  have PLog := (logs P Pp Pcap).1
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ρfloor : exp (-((numerator β W/(3*Yc)+ζ)*H N))≤ρ := lower P Pp PLog
  have ρp := (exp_pos _).trans_le ρfloor
  have bp : 0<b := mul_pos (exp_pos _) ρp
  have vol : (V:ℝ)^2/q*exp (-((rationalLoss β+ζ)*H N))≤ m := by
    have v := relative q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨pr,qbase⟩)
    rw [loss] at v
    simpa only [Nat.cast_one,one_mul] using v
  have mPos := (mul_pos (div_pos (sq_pos_of_pos Vpos) qR) (exp_pos _)).trans_le vol
  have qL : (1/2:ℝ)*H N≤log (q:ℝ) :=
    ((lt_div_iff₀ Hpos).mp Qlower).le.trans
      (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_le.mpr qbase))
  have qU : log (q:ℝ)≤(Yc+ζ)*H N :=
    (log_le_log qR (Nat.cast_le.mpr qY)).trans ((div_lt_iff₀ Hpos).mp Yrange.2).le
  have rent' : exp ((1/2:ℝ)*H N)≤(P:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr YP)
    apply (log_le_log_iff (exp_pos _) Ypos).mp
    rw [log_exp]
    exact ((lt_div_iff₀ Hpos).mp Yrange.1).le
  have volLower : exp ((2*W-Yc-3*ζ)*H N)≤(V:ℝ)^2/q := by
    apply (log_le_log_iff (exp_pos _) (div_pos (sq_pos_of_pos Vpos) qR)).mp
    rw [log_exp,log_div (pow_pos Vpos 2).ne' qR.ne',log_pow]
    have v := (lt_div_iff₀ Hpos).mp Vlow
    push_cast
    linarith only [qU,v]
  have mexp : exp ((2*W-Yc-rationalLoss β-4*ζ)*H N)≤ m := by
    have paid := (mul_le_mul_of_nonneg_right volLower (exp_pos _).le).trans vol
    rw [←exp_add] at paid
    exact (show exp ((2*W-Yc-rationalLoss β-4*ζ)*H N)=_ by congr 1; ring).le.trans paid
  have mLow : exp ((1/2:ℝ)*H N)≤ m := by
    have coef : (1/2:ℝ)≤2*W-Yc-rationalLoss β-4*ζ := by
      have l := loss_bound lo
      rw [loss] at l
      dsimp only [ζ]
      linarith only [width,l,lo,eps]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coef Hpos.le)).trans mexp
  have scale : exp (ε*H N)≤b*m := by
    have c : ε≤2*W-Yc-rationalLoss β-4*ζ-(numerator β W/(3*Yc)+ζ) := by
      dsimp only [ζ]
      linarith only [width,margin,eps]
    have paid := mul_le_mul mexp ρfloor (exp_pos _).le mPos.le
    rw [←exp_add] at paid
    have exponentPaid : ε*H N≤(2*W-Yc-rationalLoss β-4*ζ)*H N + -((numerator β W/(3*Yc)+ζ)*H N) := by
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
  have compare_q := ratio q 1 (by decide) (Nat.pow_pos (by decide)) pr qL
  have m0p : 0 < m0 := (mul_pos qR mPos).trans_le compare_q.2
  have C0 : 0≤C := div_nonneg (by positivity) (mul_pos m0p ρp).le
  have compareParent (l : ℕ) (hl : l∈CompleteBandMoment.band P) :
      0<l ∧ log (l:ℝ)≤K*H N ∧ m0/4≤(l:ℝ)*reference l 1 y M V := by
    obtain ⟨mem,pr⟩ := mem_filter.mp hl
    obtain ⟨above,bound⟩ := mem_Ioc.mp mem
    have le := bound.trans upper
    have mark : log (P:ℝ)≤log (l:ℝ) := log_le_log (Nat.cast_pos.mpr Pp) (Nat.cast_le.mpr above.le)
    have hHalf : (1/2:ℝ)*H N≤log (l:ℝ) := by
      have HP := (log_le_log (exp_pos _) rent')
      rw [log_exp] at HP
      exact HP.trans mark
    exact ⟨pr.pos,(logs l pr.pos le).1,
      (ratio l 1 (by decide) (Nat.pow_pos (by decide)) pr hHalf).1⟩
  have geometry {z : ℕ} (z0 : 0<z) (zLog : log (z:ℝ)≤K*H N)
      (j : ℕ) (j0 : 0<j) (sumLo : P≤z*j) (sumHi : z*j≤2*P*Y)
      (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
      (s : ZMod z) (v : ℕ×ℕ) (hv : v∈AuxiliaryTaggedPoints.points z 1 y M V Q r s) :
      let d₀ := FixedContentBand.dens e ⌊AuxiliaryPointDensity.radius d N z Q r v⌋₊ j
      d₀≤b ∧ ρ≤(2*exp 4)*d₀ := by
    have vv : PointData z (max y 1) M V Q r s v := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s (by decide) hQ hr hv)
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
    have h := (anchor P z (FifthSourceUnit.step Q r v).natAbs v.2 j ((v.1:ℝ)/v.2) Pp z0
      (Int.natAbs_pos.mpr (stepPositive vv).ne') j0 (AuxiliaryOriginalPair.stepLower vv)
      (by exact_mod_cast stepBound vv) bL (denominatorLe vv.denominator) t0 (t1.trans (by norm_num))
      PLog zLog sumLo sumHi)
    exact ⟨h.2.1,h.2.2⟩
  have τpos (l : ℕ) (hl : l∈CompleteBandMoment.band P) :
      0<threshold d W N P e l ∧ weight d W N P e l≤C := by
    obtain ⟨lp,_,h⟩ := compareParent l hl
    exact RetimedWideOctaveWeightCm.weight m0p ρp lp h
  refine ⟨?_,?_⟩
  · intro l hl
    refine ⟨(τpos l hl).1,?_⟩
    intro Q hQ r hr s S half
    obtain ⟨mem,pr⟩ := mem_filter.mp hl
    obtain ⟨above,bound⟩ := mem_Ioc.mp mem
    obtain ⟨lp,lLog,_⟩ := compareParent l hl
    have v (z : ℕ×ℕ) (hz : z∈S) : ρ/(2*exp 4)≤
        ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N l Q r z⌋₊ (FifthSourceUnit.step Q r z).natAbs := by
      have Yp : 0<Y := Nat.pow_pos (by decide)
      have boundY : l≤2*P*Y := bound.trans (Nat.le_mul_of_pos_right (2*P) Yp)
      have s := (geometry lp lLog 1 (by decide) (by simpa only [mul_one] using above.le)
        (by simpa only [mul_one] using boundY) Q hQ r hr s z hz).2
      exact (div_le_iff₀ (mul_pos (by norm_num) (exp_pos _))).mpr
        (s.trans_eq (mul_comm _ _))
    have sum := sum_le_sum (s:=S) v
    rw [sum_const,nsmul_eq_mul] at sum
    have low := mul_le_mul_of_nonneg_right half (div_nonneg ρp.le (show (0:ℝ)≤2*exp 4 by positivity))
    exact (show threshold d W N P e l=reference l 1 y M V/2*(ρ/(2*exp 4)) by unfold threshold; ring).le.trans
      (low.trans sum)
  · let o : Mode e₀ e 1 (by norm_num) := .octave P (fun _=>1) YP upper (fun _ _=>⟨le_rfl,le_rfl⟩)
    have envelope (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M)
        (s : ZMod q) (_ : admissible q Q r s)
        (v : ℕ×ℕ) (hv : v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s) :
        ref o.ask ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs≤b := by
      let J := CompleteBandMoment.allowed P (FifthSourceUnit.step Q r v).natAbs
      have per (l : ℕ) (hl : l∈J) :
          FixedContentBand.dens e ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ l≤b := by
        obtain ⟨mem,lp⟩ := mem_filter.mp (mem_filter.mp hl).1
        obtain ⟨above,bound⟩ := mem_Ioc.mp mem
        exact (geometry pr.pos qLog l lp.pos
          (above.le.trans (Nat.le_mul_of_pos_left l pr.pos))
          ((Nat.mul_le_mul qY bound).trans_eq (by ring)) Q hQ r hr s v hv).1
      have ordinary := sum_le_sum (s:=J) (fun l hl=>div_le_div_of_nonneg_right (per l hl) (Nat.cast_nonneg l))
      have harmonic : (∑l∈J,1/(l:ℝ))≤1 := by
        have sub : J⊆Ioc P (2*P) := fun l hl=>(mem_filter.mp (mem_filter.mp hl).1).1
        have incl := sum_le_sum_of_subset_of_nonneg sub (fun l _ _=>one_div_nonneg.mpr (Nat.cast_nonneg l : (0:ℝ)≤l))
        have frac := sum_le_sum (s:=Ioc P (2*P)) (f:=fun (l:ℕ)=>1/(l:ℝ)) (g:=fun _=>1/(P:ℝ))
          (fun l hl=>one_div_le_one_div_of_le (Nat.cast_pos.mpr Pp : (0:ℝ)<P) (Nat.cast_le.mpr (mem_Ioc.mp hl).1.le))
        have pay : (∑_l∈Ioc P (2*P),1/(P:ℝ))≤1 := by
          rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,show 2*P-P=P by omega,mul_one_div_cancel (Nat.cast_ne_zero.mpr Pp.ne' : (P:ℝ)≠0)]
        exact incl.trans (frac.trans pay)
      change (∑l∈J,1*FixedContentBand.dens e ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊ l/(l:ℝ))≤b
      simp only [one_mul]
      exact ordinary.trans (calc
        _ = b*(∑l∈J,1/(l:ℝ)) := by rw [mul_sum]; exact sum_congr rfl (fun _ _=>(mul_one_div _ _).symm)
        _ ≤ _ := mul_le_of_le_one_right bp.le harmonic)
    have observed := energy n q 1 e₀ P deg qtwo (by decide) (Nat.coprime_one_left _)
      (Nat.coprime_one_right _) (Nat.pow_pos (by decide)) qcap qL qLog rough logs rent' YP upper
      F mon irr degreeF base large b bp mLow scale envelope
    have wired : markedMean u M f (fun Q r (s : ZMod q) xs=>
        (RetimedWideOctaveLoadCm.load 1 y M V Y P Q r (f Q r) s xs (weight d W N P e))^2)≤
          (C*((q:ℝ)*(125*(b*m)))/(q:ℝ))^2 :=
      RetimedWideOctaveLoadCm.energy u f YP upper _ C _ C0
        (fun l hl => div_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (τpos l hl).1.le))
        (fun l hl=>(τpos l hl).2) (by
          rw [mul_div_cancel_left₀ _ qR.ne']
          exact observed)
    have scaleC : C*((q:ℝ)*(125*(b*m)))/(q:ℝ)≤(D N)^(100:ℝ)/q := by
      rw [show C*((q:ℝ)*(125*(b*m)))/(q:ℝ)=C*125*(b*m) by field_simp [qR.ne']]
      apply (le_div_iff₀ qR).mpr
      have h : C*125*(b*m)*q=(125*64*exp 8*exp (96*L N))*(q*m/m0) := by
        unfold C b
        rw [exp_add,show exp 8=exp 4*exp 4 by rw [←exp_add]; norm_num]
        field_simp [ρp.ne',m0p.ne']
      rw [h]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one m0p).mpr compare_q.2) |>.trans price
    exact wired.trans (pow_le_pow_left₀ (by positivity) scaleC 2)

end RetimedWidePaidOctaveCm

#print axioms RetimedWidePaidOctaveCm.field
