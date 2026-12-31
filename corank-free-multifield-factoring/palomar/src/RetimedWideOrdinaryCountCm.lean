/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryExecutedFrame
public import RetimedWidePointLowerCm
public import AuxiliaryActualIncidence
public import AuxiliaryCompletedLaw
import all AuxiliaryExecutedFrame
import all AuxiliaryActualIncidence
import all AuxiliaryCompletedLaw

@[expose] public section

/-! The real wide gate counts the ordinary indicators on the same
tagged rational population as the finite point lower bound. -/
noncomputable section
namespace RetimedWideOrdinaryCountCm

open Finset Filter Real FifthIncoming FifthIncomingPublic FifthChildAlgebra
open IntegerInputScales AuxiliaryPrintedScales
open AuxiliaryFiniteTransfer (finite)
open MainParentChildIncidences (tapeForm)
open AuxiliaryExecutedFrame (Mode)
open RetimedWideGeometryCm (degreeRate)
open scoped Classical BigOperators Topology

set_option maxRecDepth 21000
set_option maxHeartbeats 6400000

abbrev Point := FieldIncidences.Point

def indicator {n : ℕ} (q Q r Y : ℕ) (f : FieldIncidences.Form (n+2))
    (v : Point) (x : Fin (n+2) → ℤ) : ℝ :=
  ScalarPopulations.ordinary Y (FifthChildPointCase.value q Q r f v x)

def hits {n q : ℕ} (p Y y M V Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (x : Fin (n+2) → ℤ) : ℝ :=
  ∑ v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s, indicator q Q r Y f v x

theorem indicator_range {n : ℕ} (q Q r Y : ℕ) (f : FieldIncidences.Form (n+2))
    (v : Point) (x : Fin (n+2) → ℤ) :
    0 ≤ indicator q Q r Y f v x ∧ indicator q Q r Y f v x ≤ 1 := by
  unfold indicator ScalarPopulations.ordinary
  split <;> norm_num

theorem range {n q : ℕ} (p Y y M V Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (x : Fin (n+2) → ℤ) :
    0 ≤ hits p Y y M V Q r f s x ∧
      hits p Y y M V Q r f s x ≤ (AuxiliaryTaggedPoints.points q p y M V Q r s).card := by
  unfold hits
  refine ⟨sum_nonneg (fun v _ => (indicator_range q Q r Y f v x).1), ?_⟩
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := AuxiliaryTaggedPoints.points q p y M V Q r s)
      (fun v _ => (indicator_range q Q r Y f v x).2)

theorem source {n : ℕ} (p Y y M V Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) :
    (((Mode.source p).ordinarySet (tapeForm Q r f xs) Y y M V Q r).card : ℝ) =
      hits p Y y M V Q r f (0 : ZMod 1) (PhysicalFiniteSampler.decode (n+2) xs) := by
  change ((FieldIncidences.candidates (tapeForm Q r f xs) (AuxiliaryActualIncidence.carrier p y M V Q r) Y 1 0).card : ℝ) = _
  unfold hits indicator ScalarPopulations.ordinary
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext v
  have slope : FieldIncidences.slope 1 v = 0 :=
    congrArg ZMod.val (Subsingleton.elim _ (0 : ZMod 1))
  simp only [FieldIncidences.candidates, FieldIncidences.parents, mem_filter,
    one_dvd, Nat.div_one, AuxiliaryActualIncidence.nativeValue f xs v (one_dvd _), true_and,
    slope, and_true, AuxiliaryActualIncidence.carrier]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,Nat.coprime_one_right _,h.2⟩⟩

theorem internal {n q : ℕ} [Fact q.Prime] (Y y M V Q r : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q)
    (mark : marked Q r f s xs) (length : xs.length = n+2) :
    (((Mode.internal q s).ordinarySet (tapeForm Q r f xs) Y y M V Q r).card : ℝ) =
      hits 1 Y y M V Q r f s (PhysicalFiniteSampler.decode (n+2) xs) := by
  change ((FieldIncidences.candidates (tapeForm Q r f xs) (AuxiliaryActualIncidence.carrier 1 y M V Q r) Y q s.val).card : ℝ) = _
  rw [AuxiliaryActualIncidence.candidatesEq f xs s mark.1]
  have divides (v : Point) (hv : v ∈ AuxiliaryTaggedPoints.points q 1 y M V Q r s) :
      q ∣ FieldIncidences.norm (tapeForm Q r f xs) v := by
    obtain ⟨_, unit, slope⟩ := (AuxiliaryActualIncidence.pointIff s mark.1 v).mp hv
    apply (FieldIncidences.rootAtSlope _ v unit).mpr
    rw [slope, MainParentChildIncidences.onMark f s xs length mark]
    exact mark.2.2
  unfold hits indicator ScalarPopulations.ordinary
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext v
  simp only [mem_filter]
  exact ⟨fun ⟨mem,_,smooth⟩ => ⟨mem,smooth⟩, fun ⟨mem,smooth⟩ => ⟨mem,divides v mem,smooth⟩⟩

def probabilityFloor (B W Yc ε : ℝ) (N : ℕ) :=
  RetimedWidePointLowerCm.massFloor * exp (-(((1/degreeRate B+degreeRate B*W)/(3*Yc)+ε)*H N))

theorem first_moment (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (width : B ≤ W) (cut : B ≤ Yc) (cutDegree : 0 < dc) (cap : 0 ≤ K)
    (positive : 0 < ε) (small : ε ≤ 1/100)
    (uLower : (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Yc)
    (uUpper : (1/degreeRate B+degreeRate B*W)/Yc ≤ 72/25)
    (spectralMargin : (1+Yc)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y : ℕ, [NeZero q] →
    let d := degreeRate B
    let M := height d N
    let V := alphabet d W N
    let Y := alphabet dc Yc N
    n+2 = ActualFieldDegree.degree d N → 0 < p → N.Coprime p →
    (q=1 ∨ q.Prime ∧ 2<q) → log (q:ℝ) ≤ K*H N →
    (∀ l : ℕ, l.Prime → l ≤ y → ¬ l ∣ N) →
    ∀ (F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ (base : BaseFamily N n M F), ∀ Q ∈ fieldPrimes M, ∀ r ∈ offsets M,
    ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
    probabilityFloor B W Yc ε N * (AuxiliaryTaggedPoints.points q p y M V Q r s).card ≤
      finite (Q:=Q) (r:=r) N (base.form Q r) s (hits p Y y M V Q r (base.form Q r) s) := by
  filter_upwards [RetimedWidePointLowerCm.point rh grh lo hi width cut cutDegree cap
    positive small uLower uUpper spectralMargin] with N floor
  intro n q p y inst d M V Y deg pp coprime kind limited rough F mon irr degF base Q hQ r hr s admiss
  have onePoint := floor n q p y deg pp coprime kind limited rough F mon irr degF base Q hQ r hr s admiss
  unfold hits
  rw [AuxiliarySquareExpansion.sum]
  have all := sum_le_sum (s := AuxiliaryTaggedPoints.points q p y M V Q r s)
    (f := fun _ => probabilityFloor B W Yc ε N)
    (g := fun v => finite (Q:=Q) (r:=r) N (base.form Q r) s (indicator q Q r Y (base.form Q r) v))
    (fun v mem => onePoint v mem)
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using all

end RetimedWideOrdinaryCountCm

#print axioms RetimedWideOrdinaryCountCm.source
#print axioms RetimedWideOrdinaryCountCm.internal
#print axioms RetimedWideOrdinaryCountCm.first_moment
