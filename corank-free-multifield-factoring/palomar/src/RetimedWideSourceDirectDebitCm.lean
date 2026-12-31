/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideReachedTwoTailCm
public import PhysicalAuxiliaryCountLaw
public import AuxiliaryCleanTape
public import LateAuxiliaryRates
import all PhysicalAuxiliaryCountLaw
import all AuxiliaryCleanTape
import all LateAuxiliaryRates

@[expose] public section

/-! The direct source failure on the actual unmarked finite tape,
including exhaustion, the two rational tests, and ordinary count bounds. -/
noncomputable section
namespace RetimedWideSourceDirectDebitCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryCompletedLaw (expectation)
open AuxiliaryOriginalMoment (avg avgMono avgAdd avgConst count)
open AuxiliaryTaggedEnergy (labels)
open AuxiliaryTaggedPopulation (reference)
open RetimedWideOrdinaryVarianceCm (rand)
open RetimedWideGeometryCm
open FifthOwnRationalPopulation (mesh envLower)
open scoped Classical BigOperators Topology

set_option maxRecDepth 21500
set_option maxHeartbeats 8600000

theorem source (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β ε dc : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (eps : 0<ε) (epsHi : ε≤1/10000)
    (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop,∀ n p : ℕ,
      let d := degreeRate β
      let W := sourceWidth β ε
      let Yc := sourceChild β ε
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let Y := alphabet dc Yc N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → p≤alphabet (83/100) sourceCap N → N.Coprime p →
      (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F) (large : 64≤N.size),
      let f := base.form
      let μ := fun Q r => ∑v∈AuxiliaryTaggedPoints.points 1 p y M V Q r (0:ZMod 1),
        ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N 1 Q r v⌋₊
          (FifthSourceUnit.step Q r v).natAbs
      let G := fun Q r (x : Option (Fin (n+2)→ℤ)) =>
        if count 1 p y M V Q (r,0)<reference 1 p y M V/2 ∨
          RetimedWideGridProbabilityCm.bad (q:=1) p y (mesh N) M V Q (r,0)≠0
        then 1 else RetimedWideOrdinaryTwoTailCm.bad (μ Q r) (rand (Q:=Q) (r:=r) p Y y M V (f Q r) (0:ZMod 1) x)
      AuxiliaryCleanTape.tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2)
        (fun Q r xs=>G Q r (PhysicalAuxiliaryCountLaw.completed xs))≤68*(D N)^(-7*B N) := by
  let δ := degreeRate β
  have dp := (bounds lo hi eps.le epsHi).1
  filter_upwards [RetimedWideRationalCertificatesCm.source rh grh lo hi eps epsHi,
    RetimedWideReachedTwoTailCm.source rh grh lo hi eps epsHi cutDegree,
    LateAuxiliaryRates.expPrice 1 0 (1/2) one_pos le_rfl (by norm_num),
    LateAuxiliaryRates.expPrice 1 0 (1/8) one_pos le_rfl (by norm_num),
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,IntegerInputScales.geometry,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall] with
    N rational tail ratPrice gridPrice size geo fieldSize fieldPrice
  intro n p d W Yc M V y Y e deg pp pcap tag rough F mon irr degreeF base large f μ G
  obtain ⟨_,_,ratDebt,gridDebt⟩ := rational p pp pcap
  let ratBad := AuxiliaryActualRationalLaw.failures 1 p y M V
  let gridBad := RetimedWideGridProbabilityCm.bad (q:=1) p y (mesh N) M V
  let κ := 51*(D N)^(-7*B N)
  let cost := fun Q t => ratBad Q t+gridBad Q t+κ
  let E := fun Q (t : ℕ×ZMod 1) => expectation (Q:=Q) (r:=t.1) N (f Q t.1) t.2 (G Q t.1)
  have κ0 : 0≤κ := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have rat0 (Q : ℕ) (t : ℕ×ZMod 1) : 0≤ratBad Q t := by
    unfold ratBad AuxiliaryActualRationalLaw.failures
    split <;> norm_num
  have grid0 (Q : ℕ) (t : ℕ×ZMod 1) : 0≤gridBad Q t := by
    unfold gridBad RetimedWideGridProbabilityCm.bad
    split <;> norm_num
  have labelBound (Q : ℕ) (hQ : Q∈fieldPrimes M) (t : ℕ×ZMod 1) (ht : t∈labels 1 M Q) :
      E Q t≤cost Q t := by
    obtain ⟨r,s⟩ := t
    have rmem := (mem_product.mp (mem_filter.mp ht).1).1
    have z : s=0 := Subsingleton.elim _ _
    subst s
    have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=r) N (f Q r) (0:ZMod 1) := by
      simp only [AuxiliarySquareExpansion.mass,ite_true,zero_lt_one]
    have crude : E Q (r,0)≤1 := by
      have b := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size (f Q r) (0:ZMod 1) mp
        (g:=G Q r) (g':=fun _=>1) (fun _ => by unfold G RetimedWideOrdinaryTwoTailCm.bad; split <;>
          first | exact le_rfl | split <;> norm_num)
      exact b.trans_eq (AuxiliaryCompletedLaw.constant _ _ _ _)
    by_cases low : count 1 p y M V Q (r,0)<reference 1 p y M V/2
    · have rat : ratBad Q (r,0)=1 := by
        unfold ratBad AuxiliaryActualRationalLaw.failures
        rw [ite_eq_left low]
      exact crude.trans (by dsimp only [cost]; rw [rat]; linarith only [grid0 Q (r,0),κ0])
    · by_cases clear : gridBad Q (r,0)=0
      · have moment := (tail n p deg pp pcap tag rough F mon irr degreeF base Q hQ r rmem
          (le_of_not_gt low) clear).2
        have gate : ¬(count 1 p y M V Q (r,0)<reference 1 p y M V/2 ∨ gridBad Q (r,0)≠0) :=
          not_or_intro low (not_not_intro clear)
        simp only [gridBad] at gate
        simpa only [E,G,ite_eq_right gate] using
          moment.trans (by dsimp only [cost,κ]; linarith only [rat0 Q (r,0),grid0 Q (r,0)])
      · have raised : gridBad Q (r,0)=1 := by
          unfold gridBad RetimedWideGridProbabilityCm.bad at clear ⊢
          split
          · rfl
          · rename_i no
            exact (clear (ite_eq_right no)).elim
        exact crude.trans (by dsimp only [cost]; rw [raised]; linarith only [rat0 Q (r,0),κ0])
  have avgOne (I : ℕ→(ℕ×ZMod 1)→ℝ) :
      avg 1 M I=originalMean M (fun Q r => I Q (r,0)) := by
    have unfiltered (Q : ℕ) : labels 1 M Q=(offsets M) ×ˢ (univ : Finset (ZMod 1)) := by
      unfold labels
      apply filter_true_of_mem
      intro t _
      have eq : ((t.1:ZMod 1)-(Q:ZMod 1)*t.2)=1 := Subsingleton.elim _ _
      rw [eq]
      exact isUnit_one
    unfold avg originalMean
    simp only [unfiltered,Nat.cast_one,mul_one,sum_product,Fintype.sum_unique]
    rfl
  have identity :
      originalMean M (fun Q r => DyadicCoefficientDraw.tape (noise N) N.size (n+2)
        (fun xs=>G Q r (PhysicalAuxiliaryCountLaw.completed xs))) =
        originalMean M (fun Q r=>E Q (r,0)) := by
    apply congrArg (originalMean M)
    funext Q r
    have mp : 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=r) N (f Q r) (0:ZMod 1) := by
      simp only [AuxiliarySquareExpansion.mass,ite_true,zero_lt_one]
    have h := PhysicalAuxiliaryCountLaw.integrate (Q:=Q) (r:=r) N size (f Q r) (0:ZMod 1) mp (G Q r)
    simp only [PhysicalAuxiliaryCountLaw.tape,ite_true] at h
    have p : 0<noise N := Nat.pow_pos (by decide)
    exact (OriginalFiniteCoefficientLaw.original (noise N) N.size p size (n+2)
      (fun xs=>G Q r (PhysicalAuxiliaryCountLaw.completed xs))).symm.trans h
  have measure : AuxiliaryCleanTape.tapeMean (AuxiliaryActualRootLaw.sampler N large) M (n+2)
      (fun Q r xs=>G Q r (PhysicalAuxiliaryCountLaw.completed xs))=avg 1 M E := by
    rw [AuxiliaryCleanTape.tapeEq large,identity,avgOne]
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le fieldSize) : 0<(M:ℝ)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le fieldSize))))).trans_le
      (envLower rh fieldSize fieldPrice)
  have bound : avg 1 M cost≤16*exp (-((1/2:ℝ)*H N))+exp (-(1/8:ℝ)*H N)+κ := by
    unfold cost
    rw [avgAdd,avgAdd]
    exact add_le_add (add_le_add ratDebt gridDebt) (avgConst κ0 env)
  have r : exp (-((1/2:ℝ)*H N))≤(D N)^(-7*B N) := by
    simpa only [rpow_zero,one_mul,neg_mul] using ratPrice
  have g : exp (-(1/8:ℝ)*H N)≤(D N)^(-7*B N) := by
    simpa only [rpow_zero,one_mul,neg_mul] using gridPrice
  rw [measure]
  exact ((avgMono labelBound).trans bound).trans (by dsimp only [κ]; linarith only [r,g])

end RetimedWideSourceDirectDebitCm

#print axioms RetimedWideSourceDirectDebitCm.source
