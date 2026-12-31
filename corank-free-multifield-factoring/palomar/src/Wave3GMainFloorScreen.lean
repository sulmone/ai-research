/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorRetry
public import Wave3GTerminalTrial
public import Wave3GMainTerminalNorm
public import Wave3GMainRetimedStop
import all Wave3GTerminalTrial

@[expose] public section

noncomputable section
namespace Wave3GMainFloorScreen

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic FifthChildRationalPopulation
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix (Reader)
open Wave3GMainWidenedRoom TenScreenSchedule
open Wave3GPrivateTenMainInputs (degree base)
open Wave3GTerminalTrial (atPoint success success_eq)
open Wave3GTerminalScreen (score)
open scoped Classical Topology
open private rationalSmooth rooted_cofactor score_nonneg from Wave3GTerminalTrial

set_option maxRecDepth 17700
set_option maxHeartbeats 9000000

private theorem algebraicTop {B : ℚ} (bp : (0:ℝ)<B) :
    Tendsto (LatePrivateCutoffs.units B) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have y := (LatePrivateCutoffs.units_limit bp).eventually (lt_mem_nhds (half_lt_self bp))
  filter_upwards [y,timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (log ((a:ℝ)+1)/((B:ℝ)/2))] with N yL hp big
  have v0 : (0:ℝ)<LatePrivateCutoffs.units B N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ap : 0<(a:ℝ)+1 := by positivity
  have l := (div_le_iff₀ (half_pos bp)).mp big
  have u := (lt_div_iff₀ hp).mp yL
  have z := (log_le_log_iff ap v0).mp (by linarith only [l,u])
  exact Nat.cast_le.mp (show (a:ℝ)≤LatePrivateCutoffs.units B N by linarith only [z])

/-- The physical rank and chronological reports recognize an
activated norm hit on the installed Main word at the dyadic base. -/
theorem successFloor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (blo : A_10≤(B:ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime], n+2=degree N →
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ (searchWidth (B:ℝ)) N
    let y := alphabet δ 1000 N
    let Y := LatePrivateCutoffs.units B N
    ∀ {g : Polynomial (ZMod 2)} (family : BaseFamily N n M g),
    ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ (s : ZMod q),admissible q Q r s →
    ∀ large : 64≤N.size,
    let f := family.form Q r
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    ∀ xs∈(Wave3GMainTerminalTape.tape B N large E).support,
    ∀ x : Fin (n+2)→ℤ,x∈E → xs=VectorCoefficientLaw.listed x →
    ∀ bad room (kids : ℕ→Reader (Outcome N Word)),
    (15/16:ℝ)*Wave3GMainFloorRetry.rankSuccess B N n q Q r s f x ≤
    BitZFair.law.real (success rh (Link1AcceptedClosure.production_character_grh grh)
      q M V Q r y Y s (MainParentChildIncidences.tapeForm Q r f xs) bad room kids) := by
  let δ := delta_10
  let w := searchWidth (B:ℝ)
  let G := Link1AcceptedClosure.production_character_grh grh
  have bp : (0:ℝ)<B := (by norm_num [A_10] : 0<A_10).trans_le blo
  have dp : 0<δ := by norm_num [δ,delta_10]
  have wp : 0<w := by unfold w searchWidth; positivity
  filter_upwards [Wave3GTerminalScreen.terminal_leaf_cut rh G
    (AuxiliaryRationalReference.alphTop δ 1000 dp (by norm_num)) (algebraicTop bp),
    Wave3GMainTerminalNorm.arguments (W:=w) wp B (Wave3GMainTerminalNorm.main_radius_le bp)]
    with N reports bound
  intro n q prime deg δ' M V y Y g family Q hQ r hr s adm large f E xs hx x root complete
    bad room kids
  let S := childBox q y M V Q r s
  let H := S.filter (fun v=>ScalarPopulations.hit (2^base N B) q
    (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v x).natAbs)
  let F := MainParentChildIncidences.tapeForm Q r f xs
  let pay := fun w : Option (ℕ×ℕ)=>(atPoint rh G q Q r y Y F bad room kids w).mean score
  have same : F=sampledForm Q r f xs := by
    unfold F MainParentChildIncidences.tapeForm
    rw [complete,PhysicalFiniteSampler.inverse]
  have point (v : Option (ℕ×ℕ)) :
      (15/16:ℝ)*(if ∃z∈H,v=some z then 1 else 0)≤pay v := by
    by_cases hit : ∃z∈H,v=some z
    · obtain ⟨z,hz,rfl⟩ := hit
      rw [ite_eq_left ⟨z,hz,rfl⟩,mul_one]
      obtain ⟨hS,hnorm⟩ := mem_filter.mp hz
      have hAux : z∈AuxiliaryTaggedPoints.points q 1 y M V Q r s := by
        rw [←Wave3GMainFloorRational.points hQ hr s adm]
        exact hS
      have sub := AuxiliaryRawRank.internalSubset s hQ hr hAux
      have heights : AuxiliaryExecutedArguments.rational 1 Q r z≤N^3 ∧
          AuxiliaryExecutedArguments.algebraic q (sampledForm Q r f xs) z≤N^3 :=
        bound n q deg family Q hQ r hr s large xs hx z sub
      have phys := AuxiliaryTaggedPoints.physicalWithTag s (by decide : 0<1) hQ hr hAux
      have vData := FifthChildAlgebra.pointData s hQ hr phys
      have raw : FifthPrintedGateWiring.rawChecks z :=
        ⟨(denominatorData vData.denominator).1,vData.primitive⟩
      have smooth : SmoothIntervals.smooth Y
          (AuxiliaryExecutedArguments.algebraic q (sampledForm Q r f xs) z) := by
        dsimp only [Y]
        rw [complete,rooted_cofactor hQ hr hAux f x root,←Wave3GMainRetimedStop.cutoff N B]
        unfold FifthChildPointCase.value
        have dvd : (q:ℤ)∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f z x :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hnorm.1)
        change SmoothIntervals.smooth (2^base N B)
          ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f z x)/(q:ℤ)).natAbs
        rw [Wave3GExactBulkScore.div_abs q (Fact.out : q.Prime).pos _ dvd]
        exact hnorm.2
      simpa only [pay,atPoint,Option.elim,same] using
        reports q _ _ bad room z kids raw heights.1 heights.2 (rationalSmooth hAux) smooth
    · rw [ite_eq_right hit,mul_zero]
      exact score_nonneg _
  rw [success_eq]
  change (15/16:ℝ)*Wave3GTerminalRank.rankMean q M V Q r s
    (fun w=>if ∃z∈H,w=some z then 1 else 0) ≤ Wave3GTerminalRank.rankMean q M V Q r s pay
  unfold Wave3GTerminalRank.rankMean
  rw [←mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun _ _=>point _)) (Nat.cast_nonneg _)

end Wave3GMainFloorScreen

#print axioms Wave3GMainFloorScreen.successFloor
