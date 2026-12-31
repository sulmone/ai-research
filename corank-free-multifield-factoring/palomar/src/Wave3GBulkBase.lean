/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkRadius
public import PhysicalAuxiliaryBaseCenter
public import FifthSourcePairCase
import all PhysicalAuxiliaryBaseCenter
import all FifthSourcePairCase

@[expose] public section

noncomputable section
namespace Wave3GBulkBase

open Real Filter Finset Polynomial FieldIncidences
open ActualFieldDegree AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open Wave3GPhysicalAxes (stretch)
open FifthSourceIdealPair (multiplier)
open FifthWindowCase (baseForm)
open scoped Topology Classical Polynomial
set_option maxHeartbeats 2450000
set_option maxRecDepth 14600

/-- The operative centered and binary-corrected field supplies both
the exact mandatory-content unit premise and the small base shift. -/
theorem actual (κ B : ℝ) (κp : 0<κ) (κ2 : κ<2) (Bp : 0<B) :
    ∀ᶠ N : ℕ in atTop,
    let M := height κ N
    let V := alphabet κ B N
    ∀ {n q y Q r : ℕ} {P : (ZMod 2)[X]} (bf : BaseFamily N (n+1) M P)
      (_ : P.Monic) (_ : Irreducible P) (_ : P.natDegree=n+3),
    degree κ N=n+3 → Q∈fieldPrimes M → r∈offsets M →
    (∀l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀s : ZMod q,∀ w∈childBox q y M V Q r s,
    IsCoprime (FieldIncidences.evaluation (bf.form Q r) w) (multiplier Q r w) ∧
    |(FieldIncidences.evaluation (bf.form Q r) w:ℝ)|≤(noise N:ℝ)*|stretch (n+1) Q r w| := by
  filter_upwards [PhysicalAuxiliaryBaseCenter.sampled κ κp κ2,PhysicalAuxiliaryBaseCenter.scales κ κp κ2,
    AuxiliaryFieldGeometry.alphabetPower κ κ B (1/2) κp κp Bp (by norm_num),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 8]
    with N sampled scales width large
  intro M V n q y Q r P bf mono irr Pdeg degree hQ hr rough s w hw
  have data := pointData s hQ hr hw
  have Vroom : V≤3*M/4 := by
    have M4 : (4:ℝ)≤M := Nat.cast_le.mpr ((by decide : 4≤8).trans large)
    have M0 : (0:ℝ)≤M := Nat.cast_nonneg _
    have half : (M:ℝ)^(1/2:ℝ)≤M/2 := by
      rw [←sqrt_eq_rpow]
      apply sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [mul_le_mul_of_nonneg_right M4 M0]
    have le := (show (V:ℝ)≤(M:ℝ)^(1/2:ℝ) from width).trans half
    have n : 2*V≤M := by
      have h : (2:ℝ)*V≤M := by linarith only [le]
      exact_mod_cast h
    omega
  obtain ⟨anchor,digits,bits,fAnchor,fP⟩ := bf.valid Q hQ r hr
  have Pmono : (baseForm 2 (bf.form Q r)).Monic := by rw [BaseFamily.form,fP];exact mono
  have Pirr : Irreducible (baseForm 2 (bf.form Q r)) := by rw [BaseFamily.form,fP];exact irr
  have Pdegree : (baseForm 2 (bf.form Q r)).natDegree=n+3 := by rw [BaseFamily.form,fP];exact Pdeg
  have odd := FifthSourceUnit.binaryParity (bf.form Q r) w data.primitive (by omega) Pirr Pmono Pdegree
  refine ⟨FifthChildPointCase.roughUnit Vroom hQ s data (bf.form Q r) rough fAnchor odd,?_⟩
  let h := (multiplier Q r w).natAbs
  let x := Wave3GBulkRadius.rawSite data
  have d := sampled Q hQ
  rw [degree] at d
  have degreeNoise := scales.2
  rw [degree] at degreeNoise
  have power : (n+3)-1=n+1+1 := by omega
  have wpos := (Nat.zero_le _).trans_lt data.below
  have lot : (M:ℝ)*w.2≤8*(h:ℝ) := by
    have l := x.low
    change (M:ℝ)*V/8≤(h:ℝ) at l
    have k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr x.right) (show (0:ℝ)≤M from Nat.cast_nonneg _)
    change (M:ℝ)*w.2≤(M:ℝ)*V at k
    linarith only [l,k]
  have base := Wave3GProjectedCenter.base_digits (bf.c Q r) (bf.e Q r) (n+3) N r Q M w.1 w.2 h (noise N)
    (by omega) (fieldPrimeData hQ).1.pos (offsetLt hQ hr).le (fieldPrimeData hQ).2.2
    wpos data.below.le d anchor digits bits lot degreeNoise
  have ev : FieldIncidences.evaluation (bf.form Q r) w=
      FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r (bf.c Q r) (bf.e Q r)) (n+3) (w.1:ℤ) (w.2:ℤ) :=
    FifthSourcePairCase.evaluate (n+1) Q r (bf.c Q r) (bf.e Q r) w
  have mulAbs : |(multiplier Q r w:ℝ)|=(h:ℝ) := by
    change |(multiplier Q r w:ℝ)|=((multiplier Q r w).natAbs:ℝ)
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  rw [ev,stretch,abs_mul,abs_of_nonneg (pow_nonneg (show (0:ℝ)≤w.2 from Nat.cast_nonneg _) (n+1+1)),
    mulAbs,←power,←mul_assoc]
  exact base

end Wave3GBulkBase

#print axioms Wave3GBulkBase.actual
