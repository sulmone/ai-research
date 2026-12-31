/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalCellsCm
public import MainMarkedReferenceGrowthCm
public import Wave3GMainFloorCloseCells
public import Wave3GMainRoutedPoint

@[expose] public section

/-! Both rational address exceptions for the actual regular marked
Main frame have small mass on the original uniform address average. -/
noncomputable section
namespace MainMarkedAddressBudgetCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (mesh meshRanges rationalCutoff workScale)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open Wave3GMainFloorCloseCells (constant)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

def bad (q y M V j Q r : ℕ) (s : ZMod q) : Prop :=
  let S := childBox q y M V Q r s
  let m := childReference q y M V
  (S.card:ℝ) < m/2 ∨ m^2/sqrt (j:ℝ) < ((FifthChildSlopeGrid.pairSet j S).card:ℝ)

private theorem deficient_average {q y M V : ℕ} [Fact q.Prime] :
    markedMean q M (fun Q r s => if deficient q y M V Q r s then 1 else 0) = badProbability q y M V := by
  unfold markedMean badProbability
  congr 1
  apply congrArg (originalMean M)
  funext Q r
  unfold badCount
  have same (s : ZMod q) :
      (if admissible q Q r s then (if deficient q y M V Q r s then (1:ℝ) else 0) else 0) =
        if deficient q y M V Q r s then 1 else 0 := by
    by_cases h : deficient q y M V Q r s
    · simp only [h,h.1,ite_true]
    · simp [h]
  simp_rw [same,←sum_filter]
  simp

theorem rate (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop, ∀ e (q : ℕ) [Fact q.Prime], base N B≤e → e≤topBits N →
      LatePrivateCutoffs.units B N<q → q≤2^levelBits N 1 → q≤2^e →
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      markedMean q M (fun Q r s => if bad q y M V (mesh N) Q r s then 1 else 0) ≤
        17*(D N)^(-7*IntegerInputScales.B N) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C,C0,deficit⟩ := deficientProbability cg
  obtain ⟨K,K0,near⟩ := Wave3GMainFloorCloseCells.close grh
  filter_upwards [MainMarkedRationalGeometryCm.reached rh lo,MainMarkedRationalCellsCm.reached rh lo C C0,
    MainMarkedRationalCellsCm.reached rh lo K K0,MainMarkedReferenceGrowthCm.rational rh lo,
    Wave3GMainFloorRationalEnergy.paid_grid rh,MainFibreResidualSquare.payments,meshRanges,geometry,
    Dtop.eventually_ge_atTop constant] with N geo cellsC cellsK ref residual payments meshInfo ambient large
  intro e q prime eLo eHi qlow qhigh qbox M V y
  let m := childReference q y M V
  let J := (mesh N:ℝ)
  let η := (D N)^(-7*IntegerInputScales.B N)
  let T := m^2/sqrt J
  let Z := fun Q r s => ((FifthChildSlopeGrid.pairSet (mesh N) (childBox q y M V Q r s)).card:ℝ)
  let first := fun Q r s => if ((childBox q y M V Q r s).card:ℝ) < m/2 then (1:ℝ) else 0
  let last := fun Q r s => if T < Z Q r s then (1:ℝ) else 0
  have qp := prime.out.pos
  have g := geo e q eLo eHi prime.out qlow qhigh
  have jp : 0 < mesh N := (by decide : 0<2).trans_le meshInfo.1
  have mp : 0<M := (by decide : 0<32).trans_le g.profile.height
  have vp : 0<V := (by decide : 0<32).trans_le g.width
  have J0 : 0<J := Nat.cast_pos.mpr jp
  have J1 : 1≤J := Nat.one_le_cast.mpr jp
  have sqrt0 := sqrt_pos.mpr J0
  have sqrtLe : sqrt J≤J^2 := (sqrt_le_iff.mpr ⟨(zero_le_one.trans J1),le_self_pow₀ J1 (by decide)⟩).trans
    (le_self_pow₀ J1 (by decide))
  have low := ref e q eLo eHi prime.out qlow qbox
  have m0 : 0 < m := (exp_pos _).trans_le low
  have H0 : 0≤H N := by unfold H; exact mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) (zero_le_one.trans ambient.2.1)
  have W0 : 0≤workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) H0
  have mLarge : exp (H N/2) ≤ m := (exp_le_exp.mpr (by linarith only [H0])).trans low
  have paid := residual qp g.profile.height g.width g.volume (by linarith only [g.profile.logMMax,W0])
    g.heightPrice mLarge
  have Cbudget := (cellsC e q eLo eHi prime.out qlow qhigh).allowance
  have Kbudget := cellsK e q eLo eHi prime.out qlow qhigh
  have Cfull (Q : ℕ) (inQ : Q∈fieldPrimes M) : childAllowance C q M V Q ≤ m/4 := by
    apply (Cbudget Q inQ).trans
    exact div_le_div_of_nonneg_left m0.le (by norm_num) (by nlinarith only [sq_nonneg (J-1),J1])
  have Kfull (Q : ℕ) (inQ : Q∈fieldPrimes M) : childAllowance K q M V Q ≤ m/J^2 := by
    apply (Kbudget.allowance Q inQ).trans
    exact div_le_div_of_nonneg_left m0.le (sq_pos_of_pos J0) (by linarith only [sq_nonneg J])
  have badMass := deficit q y M V mp g.yFits g.vFits g.qFits g.environment m0 Cfull
  have fEq : failureBound q y M V=16*(paidError q y M V)/m^2 := by
    have q0 : (0:ℝ)<q := Nat.cast_pos.mpr qp
    have lowM : (0:ℝ)<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by have h := g.profile.height; omega)
    unfold failureBound paidError
    have mPos : 0 < childReference q y M V := m0
    dsimp only [m]
    field_simp [q0.ne',lowM.ne',g.environment.ne',mPos.ne']
    ring
  have defBound : badProbability q y M V≤16/J^2 := by
    rw [fEq] at badMass
    apply badMass.trans
    apply (div_le_iff₀ (sq_pos_of_pos m0)).mpr
    exact (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤16)).trans_eq (by ring)
  have firstBound : markedMean q M first≤16/J^2 := by
    rw [←deficient_average] at defBound
    apply le_trans _ defBound
    apply markedMono
    intro Q hQ r hr s adm
    unfold first deficient
    rw [childBoxCount hQ hr s adm]
    by_cases low : ((childBox q y M V Q r s).card:ℝ) < m/2
    · have low' : ((childBox q y M V Q r s).card:ℝ) < childReference q y M V/2 := low
      rw [ite_eq_left low,ite_eq_left (And.intro adm low')]
    · have low' : ¬((childBox q y M V Q r s).card:ℝ) < childReference q y M V/2 := low
      rw [ite_eq_right low,ite_eq_right (fun h => low' h.2)]
  have nearBound := near jp g.profile.height vp g.yFits g.vFits g.qFits g.environment
    Kbudget.numerator Kbudget.denominator Kfull paid
  have Tp : 0<T := div_pos (sq_pos_of_pos m0) sqrt0
  have lastBound : markedMean q M last≤constant/sqrt J := by
    have mono := markedMono q M last (fun Q r s => (1/T)*Z Q r s) (fun Q _ r _ s _ => by
      unfold last
      split
      · rename_i rare
        have h := (one_le_div Tp).mpr rare.le
        rwa [div_eq_mul_one_div,mul_comm] at h
      · exact mul_nonneg (one_div_nonneg.mpr Tp.le) (Nat.cast_nonneg _))
    rw [markedScale] at mono
    have p := mul_le_mul_of_nonneg_left nearBound (one_div_nonneg.mpr Tp.le)
    have eq : (1/T)*(constant*m^2/J)=constant/sqrt J := by
      unfold T
      calc
        _ = constant*sqrt J/J := by field_simp [sqrt0.ne',J0.ne',m0.ne']
        _ = _ := by
          nth_rw 2 [←sq_sqrt J0.le]
          field_simp [sqrt0.ne']
    exact mono.trans (p.trans_eq eq)
  have thinRate : 1/sqrt J≤η :=
    (div_le_div_of_nonneg_right (one_le_rpow ambient.1 (by norm_num) : 1≤MainFibreResidualSquare.powerPrice N)
      sqrt0.le).trans payments.2
  have closeRate : constant/sqrt J≤η := by
    have h : constant≤MainFibreResidualSquare.powerPrice N := large.trans (by
      unfold MainFibreResidualSquare.powerPrice
      nth_rw 1 [←rpow_one (D N)]
      exact rpow_le_rpow_of_exponent_le ambient.1 (by norm_num))
    exact (div_le_div_of_nonneg_right h sqrt0.le).trans payments.2
  have firstRate : markedMean q M first≤16*η := firstBound.trans
    ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤16) sqrt0 sqrtLe).trans
      ((show (16:ℝ)/sqrt J=16*(1/sqrt J) by ring).le.trans (mul_le_mul_of_nonneg_left thinRate (by norm_num))))
  have comb := markedMono q M (fun Q r s => if bad q y M V (mesh N) Q r s then (1:ℝ) else 0)
    (fun Q r s => first Q r s+last Q r s) (fun Q _ r _ s _ => by
      unfold bad first last Z T
      split
      · rename_i miss
        rcases miss with low | high
        · rw [ite_eq_left low]; split <;> norm_num
        · rw [ite_eq_left high]; split <;> norm_num
      · split <;> split <;> norm_num)
  rw [markedAdd] at comb
  exact comb.trans ((add_le_add firstRate (lastBound.trans closeRate)).trans_eq (by ring))

end MainMarkedAddressBudgetCm

#print axioms MainMarkedAddressBudgetCm.rate
