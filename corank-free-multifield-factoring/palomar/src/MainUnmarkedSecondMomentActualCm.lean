/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainUnmarkedSecondMomentCm
public import MainUnmarkedCoefficientPairCm
public import MainUnmarkedSecondMomentUnitsCm

@[expose] public section

/-! The exact load required by the original erasure law. One numeric
ordinary reference is fixed for the entire reached window. -/
noncomputable section
namespace MainUnmarkedSecondMomentActualCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open FifthOwnRationalPopulation (rationalCutoff reference)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenCentered (bands)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (law fieldHeight degree width)
open Wave3GMainRetimedIncidence (load)
open MainUnmarkedCoefficientPairCm (ordinaryRef anchorRef)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7800000

/-- The same window reference and original law serve all child marks.
The live caller supplies the preprocessing unit guards. -/
theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤ B) (hi : B≤ 24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (s n q : ℕ) [Fact q.Prime], s ∈ bands N i →
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let P := 2^(s-1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B≤ e → 2< q → LatePrivateCutoffs.units B N< q → q≤ 2^e' →
      ∀ (large : 64≤ N.size) (env : 0< envSize M)
        {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),
        Irreducible b → b.Monic → b.natDegree=n+2 →
        (∀ p∈sourcePrimes P,N.Coprime p) → (∀ l : ℕ,l.Prime → l≤ y → ¬l∣N) →
        let f := family.form
        let d := anchorRef B N n e e'
        let τ := fun p=>reference y M V p*d
        PhysicalRootedLaw.count (law N B large env) (PhysicalRootedLaw.mark (q:=q) f)
          (fun z=>(load y (2^e') M V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2)^2) ≤
          ((D N)^(300608:ℝ)/(q:ℝ))^2 := by
  let F := AuxiliaryOuterBand.factor 1
  filter_upwards [MainUnmarkedSecondMomentCm.reached rh grh lo hi 601,
    MainUnmarkedSecondMomentRationalCm.reached rh grh lo hi,
    MainUnmarkedCoefficientPairCm.envelope rh grh lo hi,
    MainUnmarkedCoefficientPairCm.anchor_floor rh lo hi,MainUnmarkedCoefficientPairCm.early_gap hi,
    MainMarkedEarlyLevelCm.geometry hi,MainTenSourceRationalShapeCm.geometry lo hi,
    Dtop.eventually_ge_atTop (max 1 F)]
    with N moment rational compare anchorFloor gap early shape big
  intro i s n q prime hs j e e' P M V y deg elo q2 above qcap large env b family irr monic binary
    tag rough f d τ
  have j6 : j< 6 := by fin_cases i <;> decide
  obtain ⟨ee,ee',down,_,_,_,_,_,_,_,_⟩ := early j j6
  change MainRetimedMarkedReserveCm.level N B j=e at ee
  change MainRetimedMarkedReserveCm.level N B (j+1)=e' at ee'
  rw [ee,ee'] at down
  have qE : q≤ 2^e := qcap.trans (Nat.pow_le_pow_right (by decide) down)
  have sizes := shape i q prime.out above qE
  have M0 : 0< M := (by decide : 0< 32).trans_le sizes.largeM
  have fit : V≤ 3*M/4 := (le_max_right _ _).trans sizes.fits
  have dFloor : exp (-H N)≤ d := by
    have floor := anchorFloor (n:=n) (q:=q) j j6 deg (ee.symm ▸ elo) above (ee.symm ▸ qE) M0
    simpa only [ee,ee'] using floor
  have d0 := (exp_pos _).trans_le dFloor
  let c := (D N)^(600:ℝ)*(F*d)
  have D1 : 1≤ D N := (le_max_left _ _).trans big
  have Dp : 0< D N := zero_lt_one.trans_le D1
  have f1 : 1≤ F := by
    unfold F AuxiliaryOuterBand.factor
    exact (Real.one_le_exp_iff.mpr (by norm_num)).trans (le_max_left _ _)
  have cFloor : exp (-H N)≤ c := by
    have head : 1≤ (D N)^(600:ℝ) := one_le_rpow D1 (by norm_num)
    change exp (-H N)≤ (D N)^(600:ℝ)*(F*d)
    exact dFloor.trans ((le_mul_of_one_le_left d0.le f1).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans f1) d0.le) head))
  have c0 := (exp_pos _).le.trans cFloor
  have ratio : c≤ (D N)^(601:ℝ)*d := by
    have paid : (D N)^(600:ℝ)*(F*d) ≤ (D N)^(600:ℝ)*(D N*d) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans big) d0.le)
        (rpow_nonneg Dp.le (600:ℝ))
    have power : (D N)^(600:ℝ)*D N=(D N)^(601:ℝ) := calc
      _ = (D N)^(600:ℝ)*(D N)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [←rpow_add Dp]; norm_num
    exact paid.trans_eq (by rw [←mul_assoc,power])
  obtain ⟨_,lower,logLower,_,_⟩ := rational i s q hs elo above qcap
  have sep := gap j j6 q prime.out.pos (ee'.symm ▸ qcap)
  rw [ee] at sep
  have diag := MainUnmarkedCoefficientPairCm.diagonal_of_log (Nat.cast_pos.mpr prime.out.pos)
    ((exp_pos _).trans_le lower) cFloor logLower sep
  have result := moment i s n q hs deg elo q2 above qcap large env family d c d0 c0 ratio diag
  have energy := result (fun Q hQ r hr t _ v hv => by
    have point := MainTenSourcePointBridgeCm.marked t hQ hr hv
    obtain ⟨_,_,_,upper⟩ := compare i deg elo above qcap M0 point
    refine ⟨MainUnmarkedSecondMomentUnitsCm.reached family irr monic binary fit hQ hr t tag rough hv,?_,upper⟩
    change 0 ≤ ordinaryRef B N n q e' Q r v
    unfold ordinaryRef
    let h := (FifthSourceUnit.step Q r v).natAbs
    exact PhysicalPointTest.refNonneg (.ordinary : PhysicalPointTest.Request e')
      (Nat.floor (Wave3GMainRetimedSite.radius B N n q h v)) h)
  norm_num at energy ⊢
  exact energy

end MainUnmarkedSecondMomentActualCm

#print axioms MainUnmarkedSecondMomentActualCm.reached
