/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedAddressBudgetCm
public import MainInternalRationalMoment
import all MainInternalRationalMoment

@[expose] public section

/-! The Main rational strip has a uniform second moment, with an
extra paid upper-size exception for the incoming weighted load. -/
noncomputable section
namespace MainMarkedRationalSecondMomentCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildRationalGrid
open FifthOwnRationalPopulation (rationalCutoff mesh meshRanges workScale)
open MainRetimedCutRecurrenceCm (base)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open MainInternalRationalMoment (principal principalCap)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6700000

def bad (q y M V j Q r : ℕ) (s : ZMod q) : Prop :=
  MainMarkedAddressBudgetCm.bad q y M V j Q r s ∨ 3*childReference q y M V < ((childBox q y M V Q r s).card:ℝ)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (lo : (9508/10000:ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop,∀ e (q : ℕ) [Fact q.Prime], base N B ≤ e → e ≤ topBits N → 4 ≤ q →
      LatePrivateCutoffs.units B N<q → q ≤ 2^levelBits N 1 → q ≤ 2^e →
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let m := childReference q y M V
      markedMean q M (fun Q r s=>((childBox q y M V Q r s).card:ℝ)^2) ≤ 11*m^2 ∧
      markedMean q M (fun Q r s=>if bad q y M V (mesh N) Q r s then 1 else 0) ≤ 19*(D N)^(-7*IntegerInputScales.B N) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨C,C0,energy⟩ := childResidual cg
  filter_upwards [MainMarkedAddressBudgetCm.rate rh grh lo,MainMarkedRationalGeometryCm.reached rh lo,
    MainMarkedRationalCellsCm.reached rh lo C C0,MainMarkedReferenceGrowthCm.rational rh lo,
    Wave3GMainFloorRationalEnergy.paid_grid rh,MainFibreResidualSquare.payments,meshRanges,geometry]
    with N old geometry cells ref pay payments meshInfo ambient
  intro e q prime elo ehi q4 above qcap qbox M V y m
  let J := (mesh N:ℝ)
  let U := fun Q r s => ((childBox q y M V Q r s).card:ℝ)
  let R := fun Q r s => childExcess C q y M V Q (r,s)
  let η := (D N)^(-7*IntegerInputScales.B N)
  have g := geometry e q elo ehi prime.out above qcap
  have c := (cells e q elo ehi prime.out above qcap).allowance
  have qp : 0<q := prime.out.pos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have M0 : 0<M := (by decide : 0<32).trans_le g.profile.height
  have lowM : 0<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by have h := g.profile.height; omega)
  have J2 : (2:ℝ) ≤ J := Nat.cast_le.mpr meshInfo.1
  have J0 : 0<J := by linarith only [J2]
  have sqrt0 := sqrt_pos.mpr J0
  have jp0 : 0<J^2 := sq_pos_of_pos J0
  have H0 : 0 ≤ H N := by unfold H; exact mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) (zero_le_one.trans ambient.2.1)
  have W0 : 0 ≤ workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans ambient.1) _) H0
  have mL := ref e q elo ehi prime.out above qbox
  have m0 : 0 < m := (exp_pos _).trans_le mL
  have mHalf : exp (H N/2) ≤ m := (exp_le_exp.mpr (by linarith only [H0])).trans mL
  have paid := pay qp g.profile.height g.width g.volume (by linarith only [g.profile.logMMax,W0]) g.heightPrice mHalf
  have moment : markedMean q M (fun Q r s=>(R Q r s)^2) ≤ m^2/J^2 := by
    apply le_trans _ paid
    rw [markedMeanSum]
    have e := energy q y M V M0 g.yFits g.vFits g.qFits
    unfold paidError
    have ep := g.environment
    have pay : (∑Q∈fieldPrimes M,∑t∈allowedLabels q M Q,(R Q t.1 t.2)^2) ≤ residualPrice q y M V/((3*M/4:ℕ):ℝ) :=
      (le_div_iff₀ lowM).mpr (by simpa only [R,mul_comm ((3*M/4:ℕ):ℝ)] using e)
    exact (div_le_div_of_nonneg_right pay (mul_pos ep q0).le).trans_eq (by rw [div_div]; congr 1; ring)
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) (hr : r∈offsets M) (s : ZMod q)
      (adm : admissible q Q r s) : U Q r s ≤ (9/4:ℝ)*m+R Q r s := by
    have allowance := (c Q hQ).trans (div_le_div_of_nonneg_left m0.le (by norm_num)
      (by nlinarith only [J2,sq_nonneg (J-2)] : (4:ℝ) ≤ 4*J^2))
    have guide := principalCap (y:=y) (V:=V) g.profile.height q4 prime.out hQ
    have h : |U Q r s-principal q y M V Q|-childAllowance C q M V Q ≤ R Q r s := by
      dsimp only [U,R]
      rw [←childBoxCount hQ hr s adm]
      exact le_max_left _ _
    linarith only [h,allowance,guide,le_abs_self (U Q r s-principal q y M V Q)]
  have square := markedMono q M (fun Q r s=>(U Q r s)^2) (fun Q r s=>2*((9/4:ℝ)*m)^2+2*(R Q r s)^2)
    (fun Q hQ r hr s adm=>by
      have t := pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q hQ r hr s adm) 2
      nlinarith only [t,sq_nonneg ((9/4:ℝ)*m-R Q r s)])
  rw [markedAdd,markedScale q M 2 (fun Q r s=>(R Q r s)^2)] at square
  have moment' : markedMean q M (fun Q r s=>(R Q r s)^2) ≤ m^2/4 :=
    moment.trans (div_le_div_of_nonneg_left (sq_nonneg m) (by norm_num) (by nlinarith only [J2,sq_nonneg (J-2)]))
  have mass := markedConst q M g.environment (show 0 ≤ 2*((9/4:ℝ)*m)^2 by positivity)
  refine ⟨square.trans (by linarith only [mass,moment',sq_nonneg m]),?_⟩
  have capBad := markedMono q M (fun Q r s=> if 3*m < U Q r s then (1:ℝ) else 0)
    (fun Q r s => (2/m^2)*(R Q r s)^2) (fun Q hQ r hr s adm => by
      by_cases tooBig : 3*m < U Q r s
      · rw [ite_eq_left tooBig]
        have need : (3/4:ℝ)*m ≤ R Q r s := by linarith only [tooBig,cap Q hQ r hr s adm]
        have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4:ℝ)*m) need 2
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (sq_pos_of_pos m0)).mpr
        nlinarith only [sq,sq_nonneg m]
      · rw [ite_eq_right tooBig]
        positivity)
  rw [markedScale] at capBad
  have capRate : markedMean q M (fun Q r s=>if 3*m < U Q r s then (1:ℝ) else 0) ≤ 2*η := by
    have h : (2/m^2)*(m^2/J^2)=2/J^2 := by field_simp [m0.ne',J0.ne']
    have x := (mul_le_mul_of_nonneg_left moment (div_nonneg (by norm_num) (sq_nonneg m))).trans_eq h
    have thin : 1/sqrt J ≤ η := (div_le_div_of_nonneg_right
      (one_le_rpow ambient.1 (by norm_num) : 1 ≤ MainFibreResidualSquare.powerPrice N) sqrt0.le).trans payments.2
    have sqrtFit : sqrt J ≤ J^2 := (sqrt_le_iff.mpr ⟨zero_le_one.trans (by linarith only [J2]),
        le_self_pow₀ (by linarith only [J2]) (by decide)⟩).trans (le_self_pow₀ (by linarith only [J2]) (by decide))
    exact capBad.trans (x.trans ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) sqrt0 sqrtFit).trans
      ((show (2:ℝ)/sqrt J=2*(1/sqrt J) by ring).le.trans (mul_le_mul_of_nonneg_left thin (by norm_num)))))
  have combined := markedMono q M (fun Q r s=>if bad q y M V (mesh N) Q r s then (1:ℝ) else 0)
    (fun Q r s=>(if MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s then (1:ℝ) else 0)+
      (if 3*m < U Q r s then (1:ℝ) else 0)) (fun Q _ r _ s _ => by
        by_cases a : MainMarkedAddressBudgetCm.bad q y M V (mesh N) Q r s <;>
          by_cases z : 3*m < U Q r s <;>
          simp only [m,U] at z <;> simp [bad,m,U,a,z])
  rw [markedAdd] at combined
  exact combined.trans ((add_le_add (old e q elo ehi above qcap qbox) capRate).trans_eq (by ring))

end MainMarkedRationalSecondMomentCm

#print axioms MainMarkedRationalSecondMomentCm.reached
