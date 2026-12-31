/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalRank
public import Wave3GMainTerminalNorm
public import Wave3GTerminalTrial
import all Wave3GTerminalTrial

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalTrial

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic
open Stage2PhysicalScales (pointConstant)
open FiniteExpectation OriginalFieldLaw
open FifthChildRationalPopulation (rawBox rankSpace)
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open FifthPrintedGateWiring (rawChecks)
open Wave3GTerminalScreen (score)
open Wave3GTerminalTrial (atPoint success success_eq)
open TenScreenSchedule Wave3GMainTerminalRoom
open scoped Classical Topology
open private rationalSmooth score_nonneg rooted_cofactor commute from Wave3GTerminalTrial
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

/-- Exact Main tape, padded rank, and terminal report trial on
a populated marked address at the relaxed cutoffs. -/
theorem terminal_internal_trial (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} {R Z ε : ℝ} (lo : A_10≤(B:ℝ)) (hi : (B:ℝ)≤24/25) (rp : 0<R)
    (Zp : 0<Z) (room : Z<2*(B:ℝ)) (ep : 0<ε) (es : ε≤1/100)
    (primeRoom : 1/delta_10/(3*R)<(B:ℝ))
    (rateRoom : mainTerminalLoss (B:ℝ) R+2*ε<1) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ B N
    let y := alphabet δ R N
    (∀ ℓ : ℕ, ℓ.Prime → ℓ≤y → ¬ ℓ∣N) →
    ∀ (n q : ℕ) [Fact q.Prime], n+2=ActualFieldDegree.degree δ N →
    alphabet δ B N≤q → log (q:ℝ)≤Z*H N →
    ∀ (b : Polynomial (ZMod 2)), Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (base : BaseFamily N n M b), ∀ Q∈fieldPrimes M, ∀ r∈offsets M, IsUnit (Q:ZMod N) →
    ∀ s : ZMod q, admissible q Q r s → ∀ large : 64≤N.size,
    let S := AuxiliaryTaggedPoints.points q 1 y M V Q r s
    AuxiliaryTaggedPopulation.reference q 1 y M V/2≤(S.card:ℝ) →
    let f := base.form Q r
    0<OriginalSignedRootTape.finiteMass N.size (Wave3GPrivateTenMainInputs.sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) →
    let p := Wave3GMainTerminalTape.tape B N large (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    ∀ bad readRoom (kids : ℕ → Reader (Outcome N Word)),
      (15/16)*(pointConstant/48)*exp (-((mainTerminalLoss (B:ℝ) R+2*ε)*H N)) ≤
        p.mean (keep (PhysicalAcceptedMoments.accept (N:=N) Q r f)
          (fun xs => BitZFair.law.real (success rh (Link1AcceptedClosure.production_character_grh grh)
            q M V Q r y V s (MainParentChildIncidences.tapeForm Q r f xs) bad readRoom kids))) := by
  let δ := delta_10
  have bp : (0:ℝ)<B := by linarith only [lo,show 0<A_10 by norm_num [A_10]]
  have dp : 0<δ := by norm_num [δ,delta_10]
  let G := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [Wave3GMainTerminalRank.terminal_internal_rank rh grh lo hi rp Zp room ep es primeRoom rateRoom,
    Wave3GMainTerminalNorm.arguments bp B (Wave3GMainTerminalNorm.main_radius_le bp), Wave3GTerminalScreen.terminal_leaf rh G dp bp rp]
      with N rank bound reports
  intro nz odd rough δ' M V y small n q _ deg qmin cap b irr mon bd base Q hQ r hr un s adm large S good f mp p bad readRoom kids
  let live := PhysicalAcceptedMoments.accept (N:=N) Q r f
  let hit (site : Option (ℕ×ℕ)) (xs : List (Option ℤ)) : ℝ :=
    site.elim 0 (fun v => if v∈S then DyadicSearchLaw.completed
      (fun a => ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v a)) xs else 0)
  let pay (site : Option (ℕ×ℕ)) (xs : List (Option ℤ)) : ℝ :=
    (atPoint rh G q Q r y V (MainParentChildIncidences.tapeForm Q r f xs) bad readRoom kids site).mean score
  let index := Fin (rankSpace (rawBox q M V Q r s).card)
  let decode (i : index) := PhysicalStripRank.decode q M V Q r s.val i.val
  have per (i : index) (xs : List (Option ℤ)) (hx : xs∈p.support) :
      (15/16)*(keep live (hit (decode i)) xs)≤keep live (pay (decode i)) xs := by
    by_cases guard : live xs
    · rw [keep,keep,ite_eq_left guard,ite_eq_left guard]
      cases decoded : decode i with
      | none =>
        simpa [hit,pay] using score_nonneg (atPoint rh G q Q r y V
          (MainParentChildIncidences.tapeForm Q r f xs) bad readRoom kids none)
      | some v =>
        have z : 0≤pay (some v) xs := score_nonneg _
        by_cases hS : v∈S
        · dsimp only [hit,Option.elim]
          rw [ite_eq_left hS]
          let c := PhysicalFiniteSampler.decode (n+2) xs
          have rootTape := Wave3GMainTerminalTape.supported_of_mass B N large _ mp xs hx
          have complete : xs=VectorCoefficientLaw.listed c := rootTape.1
          have root : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s := rootTape.2
          unfold DyadicSearchLaw.completed
          rw [ite_eq_left complete]
          change (15/16:ℝ)*ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v c) ≤ pay (some v) xs
          by_cases smooth : SmoothIntervals.smooth V (FifthChildPointCase.value q Q r f v c)
          · have sub := AuxiliaryRawRank.internalSubset s hQ hr hS
            have ⟨ba,bb⟩ := bound n q deg base Q hQ r hr s large xs hx v sub
            have phys := AuxiliaryTaggedPoints.physicalWithTag s (by decide : 0<1) hQ hr hS
            have vv := FifthChildAlgebra.pointData s hQ hr phys
            have raw : rawChecks v := ⟨(denominatorData vv.denominator).1,vv.primitive⟩
            have calcNorm := rooted_cofactor hQ hr hS f c root
            have same : MainParentChildIncidences.tapeForm Q r f xs=sampledForm Q r f xs := by
              unfold MainParentChildIncidences.tapeForm
              dsimp only [c] at complete
              rw [←complete]
            have leafAlg := smooth
            rw [←calcNorm,←complete] at leafAlg
            have succeeds := reports q (AuxiliaryExecutedArguments.rational 1 Q r v)
              (AuxiliaryExecutedArguments.algebraic q (sampledForm Q r f xs) v) bad readRoom v kids
              raw ba bb (rationalSmooth hS) leafAlg
            simp only [ScalarPopulations.ordinary,smooth,ite_true,mul_one]
            simpa only [pay,atPoint,Option.elim,same] using succeeds
          · simpa only [ScalarPopulations.ordinary,smooth,ite_false,mul_zero] using z
        · simpa only [hit,Option.elim,hS,ite_false,mul_zero] using z
    · simp [keep, guard]
  have weighted :
      (15/16)*Wave3GTerminalRank.rankMean q M V Q r s (fun site => p.mean (keep live (hit site))) ≤
      Wave3GTerminalRank.rankMean q M V Q r s (fun site => p.mean (keep live (pay site))) := by
    unfold Wave3GTerminalRank.rankMean
    change (15/16)*((∑ i : index, p.mean (keep live (hit (decode i)))) /
      (rankSpace (rawBox q M V Q r s).card:ℝ)) ≤ _
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←p.mean_scale]
    exact p.mono (per i)
  have p0 := rank odd rough small n q deg qmin cap b irr mon bd base Q hQ r hr un s adm large good
  have zero : keep live (fun (_ : List (Option ℤ)) => 0) = fun _ => (0:ℝ) := by
    funext x
    simp [keep]
  have scoreEq :
      (fun site => p.mean (keep live (hit site))) =
        (fun site : Option (ℕ×ℕ) => site.elim 0 (fun v => if v∈S
          then p.mean (keep live (DyadicSearchLaw.completed (fun a =>
            ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v a)))) else 0)) := by
    funext site
    cases site with
    | none => rw [show hit none = fun _ => 0 from rfl, zero]
              exact p.mean_const 0
    | some v =>
      by_cases m : v∈S
      · simp only [hit,Option.elim,m,ite_true]
      · simp only [hit,Option.elim,m,ite_false]
        exact (congrArg p.mean zero).trans (p.mean_const 0)
  rw [scoreEq] at weighted
  have weave :
      p.mean (keep live (fun xs =>
        BitZFair.law.real (success rh G q M V Q r y V s (MainParentChildIncidences.tapeForm Q r f xs)
          bad readRoom kids))) =
        Wave3GTerminalRank.rankMean q M V Q r s (fun site => p.mean (keep live (pay site))) := by
    simp_rw [success_eq]
    unfold Wave3GTerminalRank.rankMean
    exact commute p live (fun i : index => pay (decode i)) _
  rw [weave]
  calc
    _ = (15/16)*((pointConstant/48)*exp (-((mainTerminalLoss (B:ℝ) R+2*ε)*H N))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left p0 (by norm_num)).trans weighted

end Wave3GMainTerminalTrial

#print axioms Wave3GMainTerminalTrial.terminal_internal_trial
