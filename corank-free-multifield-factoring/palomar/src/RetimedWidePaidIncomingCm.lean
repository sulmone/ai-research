/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWidePaidOctaveCm

@[expose] public section

/-! All reached parent octaves on the same child-marked coefficient
tape. The complete octave square bounds pay the total incoming load. -/
noncomputable section
namespace RetimedWidePaidIncomingCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open OriginalUniformSignedScales (levelY)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open RetimedWideGeometryCm (degreeRate rationalCap rationalLoss)
open AuxiliaryTaggedPopulation (reference)
open RetimedWidePaidOctaveCm (threshold weight)
open scoped Classical BigOperators Topology

set_option maxRecDepth 24000
set_option maxHeartbeats 8900000

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K dr T ε : ℝ} (lo : 95/100≤β) (hi : β≤24/25)
    (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K)
    (drp : 0<dr) (tp : 0<T) (eps : 0<ε) (epsHi : ε≤1/10000)
    (margin : numerator β W/(3*Yc)+rationalLoss β≤β-ε) (width : β+ε≤2*W-Yc) :
    ∀ᶠ N : ℕ in atTop,∀ n q e₀ : ℕ, [Fact q.Prime] →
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
      ∀ F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size),
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := base.form
      let J := Ico e e₀
      (∀ k∈J,∀ l∈CompleteBandMoment.band (2^k),0<threshold d W N (2^k) e l ∧
        ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀s : ZMod l,
        let S := AuxiliaryTaggedPoints.points l 1 y M V Q r s
        reference l 1 y M V/2≤S.card →
        threshold d W N (2^k) e l≤∑v∈S,ref (.ordinary (e:=e))
          ⌊AuxiliaryPointDensity.radius d N l Q r v⌋₊ (FifthSourceUnit.step Q r v).natAbs) ∧
      markedMean u M f (fun Q r (s : ZMod q) xs=>
        (∑ k∈J,RetimedWideOctaveLoadCm.load 1 y M V Y (2^k) Q r (f Q r) s xs
          (weight d W N (2^k) e))^2)≤(((D N)^(103:ℝ))/(q:ℝ))^2 := by
  filter_upwards [RetimedWidePaidOctaveCm.field rh grh lo hi geom cutDegree cap drp tp eps epsHi margin width,
    IntegerInputScales.geometry,Dtop.eventually_ge_atTop (2*K)] with N octave geo largeD
  intro n q e₀ inst d M V y e Y deg qtwo qbase qY qcap top qLog rough logs F mon irr degreeF base large u f J
  let _ : Fact q.Prime := inst
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr inst.out.pos
  have entry (k : ℕ) (hk : k∈J) : Y≤2^k ∧ 2*(2^k)≤2^e₀ := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    refine ⟨Nat.pow_le_pow_right (by decide) lo,?_⟩
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hi)
  have each (k : ℕ) (hk : k∈J) := octave n q e₀ (2^k) deg qtwo qbase qY qcap top qLog rough logs
    (entry k hk).1 (entry k hk).2 F mon irr degreeF base large
  refine ⟨fun k hk=> (each k hk).1,?_⟩
  have big : (J.card:ℝ)≤(D N)^(3:ℝ) := by
    have oct := (logs (2^e₀) (Nat.pow_pos (by decide)) le_rfl).1
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at oct
    have lg : (1/2:ℝ)≤log 2 :=
      (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    have half := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg e₀)
    have eBound : (e₀:ℝ)≤2*K*H N := by linarith only [oct,half]
    have Hcap : H N≤(D N)^2 := by
      unfold H
      rw [pow_two]
      have root : (D N)^(1/3:ℝ)≤D N :=
        (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (rpow_one _)
      exact mul_le_mul root geo.2.2.2.2 (zero_le_one.trans geo.2.1) (zero_le_one.trans geo.1)
    have eq : (D N)^2*D N=(D N)^(3:ℝ) := calc
      _ = (D N)^(2:ℝ)*(D N)^(1:ℝ) := by
        rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one]
      _ = _ := by rw [←rpow_add (zero_lt_one.trans_le geo.1)]; norm_num
    have cardBound : (J.card:ℝ)≤e₀ := by
      exact_mod_cast (show J.card≤e₀ by simp only [J,Nat.card_Ico]; exact Nat.sub_le _ _)
    have first := mul_le_mul_of_nonneg_left Hcap (mul_nonneg (by norm_num : (0:ℝ)≤2) cap)
    exact cardBound.trans (eBound.trans (first.trans ((mul_le_mul_of_nonneg_right largeD (sq_nonneg (D N))).trans_eq
      (by rw [←eq]; ring))))
  have energy := RetimedWideOctaveLoadCm.aggregate J u f
    (fun k Q r s xs=>RetimedWideOctaveLoadCm.load 1 y M V Y (2^k) Q r (f Q r) s xs (weight d W N (2^k) e))
    ((D N)^(100:ℝ)) (fun k hk=>(each k hk).2)
  have eBound : (J.card:ℝ)*(D N)^(100:ℝ)≤(D N)^(103:ℝ) := by
    have h := mul_le_mul_of_nonneg_right big (rpow_nonneg (zero_le_one.trans geo.1) (100:ℝ))
    exact h.trans_eq (by rw [←rpow_add (zero_lt_one.trans_le geo.1)]; norm_num)
  exact energy.trans (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (rpow_nonneg (zero_le_one.trans geo.1) _)) qR.le) (div_le_div_of_nonneg_right eBound qR.le) 2)

end RetimedWidePaidIncomingCm

#print axioms RetimedWidePaidIncomingCm.field
