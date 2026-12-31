/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorRationalGates
public import Wave3GMainFloorParams

@[expose] public section

noncomputable section
namespace Wave3GMainFloorAddressBudget

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open AuxiliaryPrintedScales TenScreenSchedule Wave3GMainWidenedRoom
open FifthChildRationalGrid
open scoped Classical Topology

set_option maxRecDepth 17800
set_option maxHeartbeats 8400000

def bad (q y M V J Q r : ℕ) (s : ZMod q) : Prop :=
  let S := childBox q y M V Q r s
  let m := childReference q y M V
  (S.card:ℝ) < m/2 ∨ Wave3GMainFloorCloseCells.constant*m^2/sqrt (J:ℝ) <
    ((FifthChildSlopeGrid.pairSet J S).card:ℝ)

private theorem averageEq {q M : ℕ} [Fact q.Prime] (F : ℕ→ℕ→ZMod q→ℝ) :
    AuxiliaryOriginalMoment.avg q M (fun Q t=>F Q t.1 t.2)=markedMean q M F := by
  rw [markedMeanSum]
  unfold AuxiliaryOriginalMoment.avg
  have e (Q : ℕ) : AuxiliaryTaggedEnergy.labels q M Q=allowedLabels q M Q := by
    unfold AuxiliaryTaggedEnergy.labels allowedLabels
    apply Finset.filter_congr
    intro t ht
    exact isUnit_iff_ne_zero.trans sub_ne_zero
  simp only [e]

/-- Both rational exceptions at the actual last active Main
request have paid mass under the original uniform address average. -/
theorem rate (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (q : ℕ) [Fact q.Prime],
    LatePrivateCutoffs.units B N < q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let V := alphabet delta_10 (searchWidth (B:ℝ)) N
    let y := alphabet delta_10 1000 N
    let J := mesh N
    markedMean q M (fun Q r s=>if bad q y M V J Q r s then 1 else 0) ≤ 17*(D N)^(-7*IntegerInputScales.B N) := by
  let δ := delta_10
  let w := searchWidth (B:ℝ)
  have dp : 0 < δ := by norm_num [δ,delta_10]
  have bp : 0 < (B:ℝ) := (by norm_num [A_10] : 0 < A_10).trans_le blo
  have wp : 0 < w := by unfold w searchWidth; positivity
  have wlo : (959/1000:ℝ) ≤ w := by unfold w searchWidth; norm_num [A_10] at blo; linarith only [blo]
  have whi : w ≤ 973/1000 := by unfold w searchWidth; linarith only [bhi]
  let cg := Link1AcceptedClosure.production_character_grh grh
  have ref := Stage2RelaxedCarrier.relaxed_carrier_concentration rh cg
    (d:=δ) (W:=w) (dA:=δ) (A:=1000) (dP:=δ) (P:=1) (dQ:=δ) (Q:=47/50)
    (dUpper:=δ) (Upper:=1) (Z:=97/100) (ε:=1/1000) (τ:=1/2)
    dp wp dp (by norm_num) dp (by norm_num) dp (by norm_num) dp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [δ,delta_10]) (by norm_num [δ,delta_10]; linarith only [wlo])
  filter_upwards [Wave3GMainFloorParams.bounds blo bhi,Wave3GMainFloorRationalGates.close rh grh wlo whi,
    ref,(alphabetScale δ 1 dp (by norm_num)).eventually (lt_mem_nhds (by norm_num : (97/100:ℝ) < 1)),
    OriginalWeightedExcess.exponentialReserve 7 0 (1/2) (by norm_num) (by norm_num) (by norm_num),
    MainFibreResidualSquare.payments,meshRanges,geometry,timeTop.eventually_gt_atTop 0]
    with N params close deficit qhi ex payments meshInfo geo Hp
  intro q prime qmin qcap M V y J
  have qp := (Fact.out : q.Prime).pos
  obtain ⟨qlo,_,_,_,_⟩ := params q qmin qcap
  obtain ⟨mL,near⟩ := close q qlo qcap
  let m := childReference q y M V
  let T := Wave3GMainFloorCloseCells.constant*m^2/sqrt (J:ℝ)
  let G := fun Q r s => ((FifthChildSlopeGrid.pairSet J (childBox q y M V Q r s)).card:ℝ)
  let defic := fun Q r s => if ((childBox q y M V Q r s).card:ℝ) < m/2 then (1:ℝ) else 0
  let nearBad := fun Q r s => if T < G Q r s then (1:ℝ) else 0
  let η := (D N)^(-7*IntegerInputScales.B N)
  have m0 : 0 < m := (exp_pos _).trans_le mL
  have Jp : (0:ℝ) < J := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le meshInfo.1)
  have Tp : 0 < T := div_pos (mul_pos (by unfold Wave3GMainFloorCloseCells.constant;norm_num) (sq_pos_of_pos m0)) (sqrt_pos.mpr Jp)
  have qUpper : q ≤ alphabet δ 1 N := (Nat.cast_le (α:=ℝ)).mp
    ((log_le_log_iff (Nat.cast_pos.mpr qp) (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp
      (qcap.trans ((lt_div_iff₀ Hp).mp qhi).le))
  have raw := deficit q 1 (by decide) (Nat.coprime_one_left q) (Nat.pow_pos (by decide))
    qUpper (Or.inr ⟨Fact.out,qlo⟩) (by simpa only [Nat.cast_one,log_one,zero_add] using qcap)
  change AuxiliaryOriginalMoment.avg q M (fun Q t=>AuxiliaryActualRationalLaw.failures q 1 y M V Q (t.1,t.2))≤_ at raw
  rw [averageEq (fun Q r s=>AuxiliaryActualRationalLaw.failures q 1 y M V Q (r,s))] at raw
  have a : markedMean q M defic ≤ 16*exp (-((1/2:ℝ)*H N)) := by
    apply le_trans _ raw
    apply markedMono
    intro Q hQ r hr s adm
    unfold defic AuxiliaryActualRationalLaw.failures AuxiliaryOriginalMoment.count
    rw [←Wave3GMainFloorRational.reference (Fact.out : q.Prime),←Wave3GMainFloorRational.points hQ hr s adm]
  have b : markedMean q M nearBad ≤ 1/sqrt (J:ℝ) := by
    have a := markedMono q M nearBad (fun Q r s=>G Q r s/T) (fun Q _ r _ s _=>by
      unfold nearBad
      split
      · rename_i h
        exact (one_le_div Tp).mpr h.le
      · exact div_nonneg (Nat.cast_nonneg _) Tp.le)
    have near' : markedMean q M G ≤ Wave3GMainFloorCloseCells.constant*m^2/(J:ℝ) := near
    have p := mul_le_mul_of_nonneg_left near' (one_div_nonneg.mpr Tp.le)
    have h : (1/T)*(Wave3GMainFloorCloseCells.constant*m^2/(J:ℝ))=1/sqrt (J:ℝ) := by
      have c : 0 < Wave3GMainFloorCloseCells.constant := by unfold Wave3GMainFloorCloseCells.constant; norm_num
      unfold T
      field_simp [m0.ne',Jp.ne',c.ne',(sqrt_pos.mpr Jp).ne']
      exact sq_sqrt Jp.le
    rw [h] at p
    apply a.trans _
    rw [show (fun Q r s=>G Q r s/T)=(fun Q r s=>(1/T)*G Q r s) by funext Q r s; ring,markedScale]
    exact p
  have nearPay : 1/sqrt (J:ℝ) ≤ η :=
    (div_le_div_of_nonneg_right (one_le_rpow geo.1 (by norm_num) : 1 ≤ MainFibreResidualSquare.powerPrice N)
      (sqrt_nonneg _)).trans payments.2
  have rarePay : exp (-((1/2:ℝ)*H N)) ≤ η := by
    unfold η
    rw [show -((1/2:ℝ)*H N)=-(1/2:ℝ)*H N by ring,
      show -7*IntegerInputScales.B N=-(7*IntegerInputScales.B N) by ring]
    simpa only [add_zero] using ex
  have combined := markedMono q M (fun Q r s=>if bad q y M V J Q r s then 1 else 0)
    (fun Q r s=>defic Q r s+nearBad Q r s) (fun Q _ r _ s _=>by
      unfold bad defic nearBad
      split
      · rename_i f
        rcases f with l|h
        · rw [ite_eq_left l]; split <;> norm_num
        · rw [ite_eq_left h]; split <;> norm_num
      · split <;> split <;> norm_num)
  rw [markedAdd] at combined
  have fa := a.trans (mul_le_mul_of_nonneg_left rarePay (by norm_num : (0:ℝ) ≤ 16))
  exact combined.trans ((add_le_add fa (b.trans nearPay)).trans_eq (by ring))

end Wave3GMainFloorAddressBudget

#print axioms Wave3GMainFloorAddressBudget.rate
