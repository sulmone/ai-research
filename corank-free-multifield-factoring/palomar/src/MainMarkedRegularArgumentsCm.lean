/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalGeometryCm
public import Wave3GMainTerminalNorm
public import MainPrintedNormArguments
public import Batteries.Tactic.OpenPrivate
import all MainPrintedNormArguments
import all LateAuxiliaryPoolSupport

@[expose] public section

/-! Every reached regular Main rational and divided algebraic
argument fits the existing N³ physical report dispatcher. -/
noncomputable section
namespace MainMarkedRegularArgumentsCm

open Filter Finset Real FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open FifthWindowCase (topBits)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open TenScreenSchedule (delta_10)
open AuxiliaryPrintedScales (height)
open FifthChildRationalPopulation (rawBox)
open OriginalFiniteCoefficientLaw (vectors)
open MainParentChildIncidences (tapeForm)
open private vectorSupport from LateAuxiliaryPoolSupport
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6700000

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime] (e : ℕ),
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → base N B≤e → e≤topBits N → LatePrivateCutoffs.units B N < q → q≤2^levelBits N 1 →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),
      ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ (s : ZMod q) (big : 64≤N.size),
      ∀ xs∈(vectors (sigma N B) N.size (sigma_pos B big) ((by decide : 0 < 64).trans_le big) (n+2)).support,
      marked Q r (family.form Q r) s xs →
      ∀v∈rawBox q M V Q r s,
        AuxiliaryExecutedArguments.rational 1 Q r v≤N^3 ∧
        FieldIncidences.norm (tapeForm Q r (family.form Q r) xs) v/q≤N^3 := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have dp : 0 < delta_10 := by norm_num [delta_10]
  have du : delta_10 < 2 := by norm_num [delta_10]
  filter_upwards [MainMarkedRationalGeometryCm.reached rh lo,
    Wave3GMainTerminalNorm.coefficients dp du (fun N=>sigma N B) (Wave3GMainTerminalNorm.main_radius_le bp),
    PhysicalAuxiliaryBaseCenter.scales delta_10 dp du,eventually_gt_atTop 0] with N geom coef degH np
  intro n q prime e M V deg elo etop above qcap b family Q hQ r hr s big xs supported root v hv
  have jp : 0 < N.size := (by decide : 0 < 64).trans_le big
  have heightData := geom e q elo etop prime.out above qcap
  have M0 : 0 < M := (by decide : 0 < 32).trans_le heightData.profile.height
  have V0 : 0 < V := Nat.pow_pos (by decide)
  have VLe : V≤M := (Nat.le_mul_of_pos_right V V0).trans (by simpa only [pow_two] using heightData.volume)
  have MLe : M≤N := Wave3GTerminalNorm.heightLe delta_10 np
  have dv := MainPrintedNormArguments.rawPoint s VLe hv
  have rLe : r≤M := by have k := (mem_Ioc.mp hr).2; omega
  have rat : AuxiliaryExecutedArguments.rational 1 Q r v≤N^3 := by
    unfold AuxiliaryExecutedArguments.rational AuxiliaryExecutedArguments.height
    simp only [one_dvd,ite_true,Nat.div_one]
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul (rLe.trans MLe) (dv.2.trans MLe)).trans ?_)
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ np
  have support := vectorSupport (sigma_pos B big) jp (n+2) supported
  have coeff := coef deg family Q hQ r hr xs support.2
  have dLe : n+2+1≤N := by
    rw [deg]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=degree N)).trans_le (degH.1.trans MLe))
  have norm := MainInternalChildLoop.normHeight (sampledForm Q r (family.form Q r) xs) v dLe
    (by rw [deg]; exact Wave3GTerminalNorm.heightPow delta_10 N) dv.1 dv.2 coeff
  have divide := (Nat.div_le_self (FieldIncidences.norm (sampledForm Q r (family.form Q r) xs) v) q).trans norm
  exact ⟨rat,by rwa [MainParentChildIncidences.onMark _ s xs support.1 root]⟩

end MainMarkedRegularArgumentsCm

#print axioms MainMarkedRegularArgumentsCm.reached
