/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalNorm
public import Wave3FReaderFair

@[expose] public section

noncomputable section
namespace Wave3GTerminalTrial

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic
open Stage2PhysicalScales
open FiniteExpectation OriginalFieldLaw
open FifthChildRationalPopulation (rawBox rankSpace)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FifthRecursiveSourceTransaction (Result)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome ordered)
open FifthPrintedGateWiring (reject rawChecks)
open Wave3GTerminalScreen (score)
open scoped Classical Topology

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

def atPoint {N d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q Q r y Y : ℕ) (F : FieldIncidences.Form d) (bad : ℤ) (room : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) (site : Option (ℕ×ℕ)) : Reader (Result N Unit) :=
  site.elim (.done ⟨reject, (), .failed⟩) (fun v => Wave3GTerminalScreen.leaf rh grh q y Y
    (AuxiliaryExecutedArguments.rational 1 Q r v) (AuxiliaryExecutedArguments.algebraic q F v)
    v bad room kids)

def trial {N d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q M V Q r y Y : ℕ) (s : ZMod q) (F : FieldIncidences.Form d) (bad : ℤ) (room : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) : Reader (Result N Unit) :=
  (ReachedStripDigit.read rh grh s (size:=(rawBox q M V Q r s).card) rfl).bind fun rank =>
    atPoint rh grh q Q r y Y F bad room kids (PhysicalStripRank.decode q M V Q r s.val rank.val)

/-- The fixed-field terminal trial opens the actual numerical rank and
then executes the two ordinary report cutoffs with the terminal child floor. -/
theorem trial_read {N d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {q M V Q r : ℕ} (y Y : ℕ) (s : ZMod q) (F : FieldIncidences.Form d) (bad : ℤ)
    (room : ℕ) (kids : ℕ → Reader (Outcome N Word))
    (qp : 0<q) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (fit : 16≤M*V) :
    (trial rh grh q M V Q r y Y s F bad room kids).read =
      BitPrivateRankInput.rankThen q M V Q r s.val (fun i =>
        match PhysicalStripRank.decode q M V Q r s.val i with
        | none => SmallFactorStreamedTrials.ret ⟨reject, (), .failed⟩
        | some v => BitAuxiliaryTrialCursor.point rh grh N q y Y
            (AuxiliaryExecutedArguments.rational 1 Q r v) (AuxiliaryExecutedArguments.algebraic q F v)
            v (fun a => BitAuxiliaryTrialCursor.children (fun ℓ => (kids ℓ).read)
              room (ordered Y bad a.factors))) := by
  unfold trial
  refine (BitPrivateRankInput.rank_then rh grh s rfl qp hQ hr (PhysicalStripRank.stripFits fit)
    _ _ (fun i => ?_)).symm
  cases h : PhysicalStripRank.decode q M V Q r s.val i.val with
  | none => rfl
  | some v =>
    exact (Wave3GTerminalScreen.read_leaf rh grh q y Y _ _ v bad room kids).symm

private theorem tape_supported {n q Q r N : ℕ} {s : ZMod q}
    {f : FieldIncidences.Form (n+2)} {jp : 0<N.size}
    (ne : q≠1) (mp : 0<OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)) {xs : List (Option ℤ)}
    (hx : xs∈(PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=r) N jp f s).support) :
    PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) xs := by
  let C := OriginalFiniteCoefficientLaw.vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)
  let E := PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
  have eq : C.prob E=OriginalSignedRootTape.finiteMass N.size (noise N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) := PhysicalMarkedGuardMeasure.mass _ _ _ _ _
  unfold PhysicalAuxiliaryCountLaw.tape at hx
  rw [ite_eq_right ne] at hx
  change xs∈(conditioned C E).support at hx
  rw [conditioned,dite_eq_left (eq.symm ▸ mp)] at hx
  exact (mem_filter.mp hx).2

private theorem commute {X I : Type*} [Fintype I] (p : Law X) (keepThis : X→Prop)
    (scoreAt : I → X → ℝ) (d : ℝ) :
    p.mean (keep keepThis (fun xs => (∑ i : I, scoreAt i xs)/d)) =
      (∑ i : I,p.mean (keep keepThis (scoreAt i)))/d := by
  have move : keep keepThis (fun xs => (∑ i : I, scoreAt i xs)/d) =
      fun xs => d⁻¹*(∑ i : I,keep keepThis (scoreAt i) xs) := by
    funext xs
    by_cases h : keepThis xs <;> simp [keep,h,div_eq_mul_inv,mul_comm]
  rw [move,p.mean_scale,p.mean_sum]
  ring

private theorem score_nonneg {N : ℕ} (read : Reader (Result N Unit)) : 0≤read.mean score := by
  rw [←mean_const read (0:ℝ)]
  exact PrintedDovetailRound.mean_mono _ (fun z => by unfold score; split <;> norm_num)

private theorem rationalSmooth {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ}
    (hv : v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s) :
    SmoothIntervals.smooth y (AuxiliaryExecutedArguments.rational 1 Q r v) := by
  obtain ⟨_, hn, row, _⟩ := mem_filter.mp hv
  have data := FifthIncoming.tagData (by decide : 0<1) hn
  have h := data.2.2.2.1
  simpa [AuxiliaryExecutedArguments.rational,AuxiliaryExecutedArguments.height,
    PhysicalRationalHistogram.numerator] using h

private theorem rooted_cofactor {n q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q}
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v : ℕ×ℕ}
    (hv : v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s)
    (f : FieldIncidences.Form (n+2)) (a : Fin (n+2)→ℤ)
    (root : a∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) :
    AuxiliaryExecutedArguments.algebraic q (sampledForm Q r f (VectorCoefficientLaw.listed a)) v =
      FifthChildPointCase.value q Q r f v a := by
  have vv : FifthChildAlgebra.PointData q (max y 1) M V Q r s v := by
    have phys := AuxiliaryTaggedPoints.physicalWithTag s (by decide : 0<1) hQ hr hv
    with_reducible exact FifthChildAlgebra.pointData s hQ hr phys
  let F := sampledForm Q r f (VectorCoefficientLaw.listed a)
  have divides : q∣FieldIncidences.norm F v := (FieldIncidences.rootAtSlope F v
    (FifthChildAnyModulus.denominatorUnit vv)).2 (by
    rw [FifthChildAnyModulus.pointSlope vv]
    exact root)
  rw [AuxiliaryExecutedArguments.algebraic,ite_eq_left divides]
  unfold FieldIncidences.norm FifthChildPointCase.value
  exact (Int.natAbs_ediv_of_dvd (Int.ofNat_dvd_left.mpr divides)).symm

/-- The actual bit-stream success event for a fresh rank and reports
after a fixed field word has been installed. -/
def success {N d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q M V Q r y Y : ℕ) (s : ZMod q) (F : FieldIncidences.Form d) (bad : ℤ) (room : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) : Set BitZFair.Bits :=
  Wave3FReaderFair.event (trial rh grh q M V Q r y Y s F bad room kids)
    (fun z => !z.outcome.failedFlag)

theorem success_eq {N d : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q M V Q r y Y : ℕ) (s : ZMod q) (F : FieldIncidences.Form d) (bad : ℤ) (room : ℕ)
    (kids : ℕ → Reader (Outcome N Word)) :
    BitZFair.law.real (success rh grh q M V Q r y Y s F bad room kids) =
      Wave3GTerminalRank.rankMean q M V Q r s (fun z =>
        (atPoint rh grh q Q r y Y F bad room kids z).mean score) := by
  unfold success
  rw [Wave3FReaderFair.fair_probability]
  have eq : (fun z : Result N Unit => if !z.outcome.failedFlag then (1:ℝ) else 0)=score := by
    funext z
    cases h : z.outcome.failedFlag <;> simp [score,h]
  rw [eq, trial, mean_bind]
  exact Wave3GTerminalLaw.physical_rank_mean rh grh (M:=M) (V:=V) (Q:=Q) (r:=r) s
    (fun z => (atPoint rh grh q Q r y Y F bad room kids z).mean score)

/-- On a populated marked terminal address, the raw dyadic coefficient
law, physical field guard, exact padded rank and both report readers
have a joint success rate on the real fair suffix. -/
theorem terminal_internal_trial (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B R Z ε : ℝ} (lo : 19/20≤B) (hi : B≤24/25) (rp : 0<R)
    (Zp : 0<Z) (room : Z<2*B) (ep : 0<ε) (es : ε≤1/20)
    (primeRoom : 1/degreeCoefficient B/(3*R)<B)
    (rateRoom : RelaxedAuxiliaryTree.auxTerminalLoss B R (degreeCoefficient B)+2*ε<1) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    let δ := degreeCoefficient B
    let M := height δ N
    let V := alphabet δ B N
    let y := alphabet δ R N
    (∀ ℓ : ℕ, ℓ.Prime → ℓ≤y → ¬ ℓ∣N) →
    ∀ (n q : ℕ) [Fact q.Prime], n+2=ActualFieldDegree.degree δ N →
    alphabet δ B N≤q → log (q:ℝ)≤Z*H N →
    ∀ (b : Polynomial (ZMod 2)), Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (base : BaseFamily N n M b), ∀ Q∈fieldPrimes M, ∀ r∈offsets M, IsUnit (Q:ZMod N) →
    ∀ s : ZMod q, admissible q Q r s → ∀ jp : 0<N.size,
    let S := AuxiliaryTaggedPoints.points q 1 y M V Q r s
    AuxiliaryTaggedPopulation.reference q 1 y M V/2≤(S.card:ℝ) →
    let f := base.form Q r
    0<OriginalSignedRootTape.finiteMass N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) →
    let p := PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=r) N jp f s
    ∀ bad readRoom (kids : ℕ → Reader (Outcome N Word)),
      (15/16)*(pointConstant/48)*exp (-((RelaxedAuxiliaryTree.auxTerminalLoss B R δ+2*ε)*H N)) ≤
        p.mean (keep (PhysicalAcceptedMoments.accept (N:=N) Q r f)
          (fun xs => BitZFair.law.real (success rh (Link1AcceptedClosure.production_character_grh grh)
            q M V Q r y V s (MainParentChildIncidences.tapeForm Q r f xs) bad readRoom kids))) := by
  let δ := degreeCoefficient B
  have bp : 0<B := by linarith only [lo]
  have dp : 0<δ := by dsimp only [δ,degreeCoefficient]; positivity
  have du : δ<2 := by dsimp only [δ,degreeCoefficient]; linarith only [hi]
  let G := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [Wave3GTerminalLaw.terminal_internal_rank rh grh lo hi rp Zp room ep es primeRoom rateRoom,
    Wave3GTerminalNorm.arguments dp du bp, Wave3GTerminalScreen.terminal_leaf rh G dp bp rp]
      with N rank bound reports
  intro nz odd rough δ' M V y small n q _ deg qmin cap b irr mon bd base Q hQ r hr un s adm jp S good f mp p bad readRoom kids
  let live := PhysicalAcceptedMoments.accept (N:=N) Q r f
  let hit (site : Option (ℕ×ℕ)) (xs : List (Option ℤ)) : ℝ :=
    site.elim 0 (fun v => if v∈S then DyadicSearchLaw.completed
      (fun a => ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v a)) xs else 0)
  let pay (site : Option (ℕ×ℕ)) (xs : List (Option ℤ)) : ℝ :=
    (atPoint rh G q Q r y V (MainParentChildIncidences.tapeForm Q r f xs) bad readRoom kids site).mean score
  let index := Fin (rankSpace (rawBox q M V Q r s).card)
  let decode (i : index) := PhysicalStripRank.decode q M V Q r s.val i.val
  have qOne : q≠1 := (Fact.out : q.Prime).ne_one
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
          have rootTape := tape_supported qOne mp hx
          have complete : xs=VectorCoefficientLaw.listed c := rootTape.1
          have root : c∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s := rootTape.2
          unfold DyadicSearchLaw.completed
          rw [ite_eq_left complete]
          change (15/16:ℝ)*ScalarPopulations.ordinary V (FifthChildPointCase.value q Q r f v c) ≤ pay (some v) xs
          by_cases smooth : SmoothIntervals.smooth V (FifthChildPointCase.value q Q r f v c)
          · have sub := AuxiliaryRawRank.internalSubset s hQ hr hS
            have ⟨ba,bb⟩ := bound n q deg base Q hQ r hr s jp xs hx v sub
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
  have p0 := rank odd rough small n q deg qmin cap b irr mon bd base Q hQ r hr un s adm jp good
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
    _ = (15/16)*((pointConstant/48)*exp (-((RelaxedAuxiliaryTree.auxTerminalLoss B R δ+2*ε)*H N))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left p0 (by norm_num)).trans weighted

end Wave3GTerminalTrial

#print axioms Wave3GTerminalTrial.trial_read
#print axioms Wave3GTerminalTrial.terminal_internal_trial
