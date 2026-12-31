/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GStage3Bulk
public import Wave3GSourceRepresentative
public import Wave3GSourcePointDebit
public import Batteries.Tactic.OpenPrivate
import all Wave3GSourcePointDebit

@[expose] public section

noncomputable section
namespace Wave3GStage3SourceTail

open Real Filter Finset Polynomial IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthIncomingPublic FifthChildRationalGrid FifthChildAlgebra
open FieldIncidences FiniteExpectation OriginalFieldLaw
open FifthOwnRationalPopulation (rootScale)
open FifthSourceIdealPair (multiplier)
open Wave3GPhysicalFibreTape (decode)
open Wave3GCentralFibreGuard (central)
open Wave3GPhysicalSourceObs (observe)
open private admissible_of_dvd from Wave3GSourcePointDebit
open scoped Classical Topology Polynomial
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000

/-- The selected ordinary source coordinate reaches the very
conditional law on which the Stage 3 bulk failure bound holds. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀(q : ℕ) [Fact q.Prime],
      let a := B-eta_copp
      let W := (s.pHi+B)/2
      let A := alphabet kappa_u W N
      let V := alphabet kappa_u B N
      let M := height kappa_u N
      let y := alphabet kappa_u s.pLo N
      let e := bits kappa_u a N
      let ε := min (margin/48) (1/100)
      let mR := childReference q y M V
      let j := ShortDescent.angleBins N
      let J := N.size^3
      let bad (Q r : ℕ) (label : ZMod q) := deficient q y M V Q r label ∨
        mR^2/(j:ℝ)^4<sumErrors C q y j M V Q r label ∨
        mR^2/(J:ℝ)^4<sumErrors C q y J M V Q r label
      2^e≤q → q≤alphabet kappa_u s.a1 N →
      markedMean q M (fun Q r label => if bad Q r label then 1 else 0)≤
        exp (-((2*B-s.a1-1/(3*kappa_u*s.pLo)-2*ε)*H N)) ∧
      ∀{n Q r ys : ℕ} {β : (ZMod 2)[X]} (bf : BaseFamily N (n+1) M β),
        β.Monic → Irreducible β → β.natDegree=n+3 →
        ActualFieldDegree.degree kappa_u N=n+3 → n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
        (∀p : ℕ,p.Prime → p≤y → ¬p∣N) → Q∈fieldPrimes M → r∈offsets M →
        ∀ v : Point,PointData 1 ys M A Q r 0 v → v.2.Coprime q → ¬bad Q r (FieldIncidences.slope q v) →
        let f := bf.form Q r
        IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
        ∀(z : ℤ) (b : ℕ) (jp : 0<N.size),0<b → (b:ℝ)≤IntegerInputScales.B N →
        q∣z.natAbs → 0<z.natAbs → z.natAbs≤N^3 →
        let tape := SharedRootDrawCm.coefficientLaw N (n+1) jp
        let obs := fun xs => observe (Q:=Q) (r:=r) f v xs=some z
        (∃ xs∈tape.support,obs xs ∧ central N (n+3) xs) →
        (conditioned tape obs).prob (fun xs => ∀w∈childBox q y M V Q r (FieldIncidences.slope q v),¬ScalarPopulations.hit (2^e) q
          (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (decode (n+3) xs)).natAbs)≤1/(D N)^(6*b) := by
  obtain ⟨C,C0,bulk⟩ := Wave3GStage3Bulk.actual rh grh close Bcap mp incoming valid
  refine ⟨C,C0,?_⟩
  filter_upwards [bulk] with N bulk
  intro q prime a W A V M y e ε mR j J bad qLo qHi
  obtain ⟨avg,tail⟩ := bulk q qLo qHi
  refine ⟨avg,?_⟩
  intro n Q r ys β bf bm bi bd dg dim cap rough hQ hr v point vu good f unit z b jp bp bN mark z0 zN tape obs known
  let label : ZMod q := (v.1:ZMod q)*(v.2:ZMod q)⁻¹
  have vl : FieldIncidences.slope q v=label.val := rfl
  have labelEq : (FieldIncidences.slope q v:ZMod q)=label := by rw [vl,ZMod.natCast_zmod_val]
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt point.below
  have bound := denominatorLe point.denominator
  have A2 : A≤2*v.2 := by
    have d := (denominatorData point.denominator).2.1
    omega
  have BW : B≤W := by
    have lt := valid.2.1
    change B≤(s.pHi+B)/2
    linarith only [lt,incoming]
  have VA := Wave3GStage3Bulk.alphabet_mono kappa_u_pos BW N
  have step : multiplier Q r v≠0 := by
    have h := stepPositive point
    rw [FifthSourceUnit.step] at h
    exact neg_ne_zero.mp h.ne'
  have strip : |(v.1:ℝ)/v.2|≤1 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    exact (div_le_one (Nat.cast_pos.mpr vb)).mpr (Nat.cast_le.mpr point.below.le)
  obtain ⟨c,value,centre⟩ := Wave3GSourceRepresentative.actual jp f v z known
  have qMark : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs := by rw [value];exact mark
  have ad : admissible q Q r label := by
    rw [←labelEq]
    exact admissible_of_dvd f v vu unit c qMark
  have no : ¬bad Q r label := by rw [←labelEq];exact good
  have pay := tail bf bm bi bd dg dim cap rough hQ hr label ad no v vb point.primitive vu step strip
    ⟨point.below.le.trans bound,bound⟩ (VA.trans A2) vl c b jp bp bN centre qMark
    (by rw [value];exact z0) (by rw [value];exact zN)
  have obsEq := Wave3GStage3Bulk.observation_eq (Q:=Q) (r:=r) f v z
  change (fun xs => observe (Q:=Q) (r:=r) f v xs=some z)=_ at obsEq
  unfold obs
  rw [obsEq,labelEq,←value]
  exact pay.2

end Wave3GStage3SourceTail

#print axioms Wave3GStage3SourceTail.actual
