/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideReachedTwoTailCm
public import LateAuxiliaryRates
public import RetimedWideMarkNormalizationCm
import all LateAuxiliaryRates
import all LateAuxiliaryMarkNormalization

@[expose] public section

/-! Direct failure of a reached internal row under its physical
root mark. It includes both rational tests and the two-sided ordinary
count test, at the weighted recurrence seed. -/
noncomputable section
namespace RetimedWideMarkedDirectDebitCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest AuxiliaryOriginalMoment
open AuxiliaryTaggedEnergy (labels)
open AuxiliaryTaggedPopulation (reference)
open AuxiliaryCompletedLaw (expectation)
open AuxiliaryFiniteTransfer (finite)
open AuxiliarySquareExpansion (mass)
open RetimedWideOrdinaryVarianceCm (rand fails)
open OriginalMainProxyConcentration (error)
open RetimedWideGeometryCm
open FifthOwnRationalPopulation (mesh)
open private admissibleLabel from LateAuxiliaryMarkNormalization
open scoped Classical BigOperators Topology

set_option maxRecDepth 21500
set_option maxHeartbeats 8700000

theorem internal (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β : ℚ} {ε P dc : ℝ} (lo : (95/100:ℝ)≤β) (hi : (β:ℝ)≤24/25)
    (eps : 0<ε) (epsHi : ε≤1/10000) (parent : (β:ℝ)≤P) (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop, ∀ n q : ℕ, [Fact q.Prime] →
      LatePrivateCutoffs.units β N<q → q≤alphabet (degreeRate β) P N →
      let d := degreeRate β
      let W := innerWidth β ε P
      let Yc := child β ε P
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let Y := alphabet dc Yc N
      n+2=degree d N → (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size),
      let u := AuxiliaryActualRootLaw.sampler N large
      let f := base.form
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      let e := bits dc Yc N
      let μ := fun Q r (s : ZMod q) => ∑ v∈AuxiliaryTaggedPoints.points q 1 y M V Q r s,
        ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊
          (FifthSourceUnit.step Q r v).natAbs
      let G := fun Q r (s : ZMod q) (c : Fin (n+2)→ℤ) =>
        if count q 1 y M V Q (r,s)<reference q 1 y M V/2 ∨
          RetimedWideGridProbabilityCm.bad 1 y (mesh N) M V Q (r,s)≠0 then 1 else
          RetimedWideOrdinaryTwoTailCm.bad (μ Q r s) (rand (Q:=Q) (r:=r) 1 Y y M V (f Q r) s (some c))
      1/8≤ mass ∧ markedMean u M f (fun Q r s xs => G Q r s (PhysicalFiniteSampler.decode (n+2) xs)) ≤
        5000*(D N)^(-7*B N) := by
  let δ := degreeRate β
  let η := ε/8
  have Pp : 0<P := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le parent
  have dp := (bounds lo hi eps.le epsHi).1
  have ηp : 0<η := by unfold η; positivity
  have cut : 0≤P+η := add_nonneg Pp.le ηp.le
  filter_upwards [RetimedWideRationalCertificatesCm.internal rh grh lo hi eps epsHi parent,
    RetimedWideReachedTwoTailCm.internal rh grh lo hi eps epsHi parent cutDegree,
    RetimedWideMarkNormalizationCm.original rh dp dp Pp cut,
    RetimedWideCompletedDebtCm.bound dp.le cut,
    LateAuxiliaryRates.expPrice 1 0 (1/2) one_pos le_rfl (by norm_num),
    LateAuxiliaryRates.expPrice 1 0 (1/8) one_pos le_rfl (by norm_num),
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,IntegerInputScales.geometry,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall] with
    N rational tail normalize complete ratPrice gridPrice size geom fieldSize fieldPrice
  intro n q inst above top d W Yc M V y Y deg rough P₂ mon irr degreeF base large u f markedMass e μ G
  have pr : q.Prime := inst.out
  let _ : NeZero q := ⟨pr.ne_zero⟩
  obtain ⟨qLarge,qcap,_,_,ratDebt,gridDebt⟩ := rational q pr above top
  obtain ⟨massL,massU,normalized⟩ := normalize n q deg qLarge qcap top large f
  have massP : 0< markedMass := (by norm_num : (0:ℝ)<1/8).trans_le massL
  let ratBad := AuxiliaryActualRationalLaw.failures q 1 y M V
  let gridBad := RetimedWideGridProbabilityCm.bad (q:=q) 1 y (mesh N) M V
  let κ := 51*(D N)^(-7*B N)
  let debt := fun Q t => ratBad Q t+gridBad Q t+κ
  have κ0 : 0≤κ := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have rat0 (Q : ℕ) (t : ℕ×ZMod q) : 0≤ratBad Q t := by
    unfold ratBad AuxiliaryActualRationalLaw.failures
    split <;> norm_num
  have grid0 (Q : ℕ) (t : ℕ×ZMod q) : 0≤gridBad Q t := by
    unfold gridBad RetimedWideGridProbabilityCm.bad
    split <;> norm_num
  have debt0 (Q : ℕ) (_ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (_ : t∈labels q M Q) : 0≤debt Q t :=
    add_nonneg (add_nonneg (rat0 Q t) (grid0 Q t)) κ0
  have positive (Q : ℕ) (_ : Q∈fieldPrimes M) (r : ℕ) (_ : r∈offsets M)
      (s : ZMod q) (adm : admissible q Q r s) : 0< mass (Q:=Q) (r:=r) N (f Q r) s :=
    (complete n q Q r deg qcap (Or.inr ⟨pr,qLarge⟩) (f Q r) s (Or.inr adm)).1
  have label (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (G Q t.1 t.2)≤debt Q t := by
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have adm := (admissibleLabel (Or.inr pr) ht).resolve_left pr.ne_one
    have live := positive Q hQ t.1 hr t.2 adm
    have unit (c : Fin (n+2)→ℤ) : G Q t.1 t.2 c≤1 := by
      unfold G RetimedWideOrdinaryTwoTailCm.bad
      split <;> first | exact le_rfl | split <;> norm_num
    have crude := (AuxiliarySquareExpansion.mono size (f Q t.1) t.2 live.le unit).trans
      (AuxiliarySquareExpansion.constant size (f Q t.1) t.2 live zero_le_one)
    by_cases low : AuxiliaryOriginalMoment.count q 1 y M V Q t < reference q 1 y M V/2
    · have rat : ratBad Q t=1 := by
        unfold ratBad AuxiliaryActualRationalLaw.failures
        rw [ite_eq_left low]
      exact crude.trans (by dsimp only [debt]; rw [rat]; linarith only [grid0 Q t,κ0])
    · by_cases clear : gridBad Q t=0
      · have literal : AuxiliaryCompletedLaw.missing (Q:=Q) (r:=t.1) N (f Q t.1) t.2=0 :=
          AuxiliaryCompletedLaw.missingRoot (f Q t.1) t.2 pr.ne_one live
        have estimate := (tail n q pr above top deg rough P₂ mon irr degreeF base Q hQ t.1 hr t.2 adm
          (le_of_not_gt low) clear).2
        let event := fun x => RetimedWideOrdinaryTwoTailCm.bad (μ Q t.1 t.2)
          (rand (Q:=Q) (r:=t.1) 1 Y y M V (f Q t.1) t.2 x)
        change expectation (Q:=Q) (r:=t.1) N (f Q t.1) t.2 event≤κ at estimate
        have eq : expectation (Q:=Q) (r:=t.1) N (f Q t.1) t.2 event =
            finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (G Q t.1 t.2) := by
          unfold expectation
          rw [literal,zero_mul,add_zero]
          unfold G
          have good : ¬(count q 1 y M V Q t<reference q 1 y M V/2 ∨ gridBad Q t≠0) :=
            not_or_intro low (not_not_intro clear)
          simp only [gridBad] at good
          simp only [ite_eq_right good,event]
        rw [eq] at estimate
        exact estimate.trans (by dsimp only [debt]; linarith only [rat0 Q t,grid0 Q t])
      · have too : gridBad Q t=1 := by
          unfold gridBad RetimedWideGridProbabilityCm.bad at clear ⊢
          split
          · rfl
          · rename_i no
            exact (clear (ite_eq_right no)).elim
        exact crude.trans (by dsimp only [debt]; rw [too]; linarith only [rat0 Q t,κ0])
  let w := AuxiliaryPrintedNativeMoments.weight (q:=q) N f
  have numerator : markedMean u M f (fun Q r s xs => G Q r s (PhysicalFiniteSampler.decode (n+2) xs)) ≤
      markedMean u M f (fun Q r s _ => debt Q (r,s)) := by
    rw [←AuxiliaryPrintedNativeMoments.markedTape large f G positive]
    rw [←AuxiliaryPrintedNativeMoments.markedTape large f (fun Q r s _=>debt Q (r,s)) positive]
    apply avgMono
    intro Q hQ t ht
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have adm := (admissibleLabel (Or.inr pr) ht).resolve_left pr.ne_one
    have live := positive Q hQ t.1 hr t.2 adm
    have same : finite (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (fun _=>debt Q t)=debt Q t := by
      have pos : 0<OriginalSignedRootTape.finiteMass N.size (noise N)
          (FifthChildRootLaw.event (Q:=Q) (r:=t.1) (f Q t.1) t.2) := by
        simpa only [AuxiliarySquareExpansion.mass,ite_eq_right pr.ne_one] using live
      simp only [finite,ite_eq_right pr.ne_one,OriginalUniformBandMix.rootMeanConst _ pos]
    rw [same]
    have wt : 0≤w Q t := mul_nonneg (Nat.cast_nonneg _) live.le
    exact mul_le_mul_of_nonneg_left (label Q hQ t ht) wt
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le fieldSize) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le fieldSize))))).trans_le
      (FifthOwnRationalPopulation.envLower rh fieldSize fieldPrice)
  have price : avg q M debt≤16*exp (-((1/2:ℝ)*H N))+exp (-(1/8:ℝ)*H N)+κ := by
    unfold debt
    rw [avgAdd,avgAdd]
    exact add_le_add (add_le_add ratDebt gridDebt) (avgConst κ0 env)
  have rate := ((div_le_div_of_nonneg_right numerator massP.le).trans (normalized debt debt0)).trans
    (mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ)≤24))
  have r : exp (-((1/2:ℝ)*H N))≤(D N)^(-7*B N) := by
    simpa only [rpow_zero,one_mul,neg_mul] using ratPrice
  have g : exp (-(1/8:ℝ)*H N)≤(D N)^(-7*B N) := by
    simpa only [rpow_zero,one_mul,neg_mul] using gridPrice
  have seed0 : 0≤(D N)^(-7*B N) := rpow_nonneg (zero_le_one.trans geom.1) _
  have paid : markedMean u M f (fun Q r s xs=>G Q r s (PhysicalFiniteSampler.decode (n+2) xs))/markedMass≤
      1632*(D N)^(-7*B N) := rate.trans (by dsimp only [κ]; linarith only [r,g])
  have result := (div_le_iff₀ massP).mp paid
  exact ⟨massL,result.trans ((mul_le_mul_of_nonneg_left massU (mul_nonneg (by norm_num) seed0)).trans
    (by nlinarith only [seed0]))⟩

end RetimedWideMarkedDirectDebitCm

#print axioms RetimedWideMarkedDirectDebitCm.internal
