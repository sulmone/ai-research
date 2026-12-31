/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyFibreParentMeanCm
public import MainMarkedLateParentPaymentCm
public import Batteries.Tactic.OpenPrivate
public import MainMarkedPhysicalLateErasureCm
public import MainMarkedOwnMassCm
import all MainRetimedPlanRateCm

@[expose] public section

/-! The failure of the actual late Main erasure gate is paid by the
reciprocal weight used in the reached complete-band load. -/
noncomputable section
namespace MainMarkedEarlyParentPaymentCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily marked)
open FifthOwnRationalPopulation (rationalCutoff mesh)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma)
open MainRetimedMarkedReserveCm (level step)
open MainRetimedCutRecurrenceCm (base stop)
open private stock_geometry from MainRetimedPlanRateCm
open MainRoutedSchedule (levelBits)
open MainMarkedOctaveNormalizationCm (anchor ordinary population weight)
open MainParentChildIncidences (carrier tapeForm)
open MainMarkedFibreParentMeanCm (constant)
open OriginalSignedRootTape (finiteMean)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7700000

open MainMarkedLateParentPaymentCm (loss)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n p Q r : ℕ} [Fact p.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → 1 ≤ j → j < 6 → 2 < p → p ≤ 2^e → LatePrivateCutoffs.units B N < p → 2^e' < p →
      (∀ q : ℕ,q.Prime → q ≤ y → ¬q∣N) → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod p,admissible p Q r s →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (_big : 64 ≤ N.size),
      let f := family.form Q r
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let μ := finiteMean N.size (sigma N B) T (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
      ∀ (xs : List (Option ℤ)) (bad : ∀ q : ℕ,ZMod q→Prop),
      let erased := loss B N e e' Q r f s xs bad
      let own := MainMarkedOwnMassCm.bad (N:=N) B y (2^e') M V Q r f s (PhysicalFiniteSampler.decode (n+2) xs)
      (if marked Q r f s xs ∧ ¬own ∧ μ/4 < erased then 1/(p:ℝ) else 0) ≤ 
        (if marked Q r f s xs then (4/constant)*weight N e e' B p*erased else 0) := by
  have br : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  filter_upwards [MainMarkedEarlyFibreParentMeanCm.reached rh grh lo hi,MainMarkedEarlyLevelCm.geometry hi,stock_geometry,
    MainMarkedReferenceGrowthCm.rational rh lo,MainMarkedEarlyAxisCm.axis_bounds rh lo hi]
    with N lower levels stock growth shape
  intro n p Q r prime j e e' M V y deg j1 j6 p2 pcap above active rough hQ hr s adm
    b irr mon bd family big f T μ xs bad erased own
  have c0 : 0 < constant := div_pos zero_lt_one (mul_pos (by norm_num) ((exp_pos _).trans_le (le_max_left _ _)))
  have erased0 : 0 ≤ erased := sum_nonneg (fun q _=>sum_nonneg (fun t _=>by split <;> positivity))
  have priced0 : 0 ≤ (4/constant)*weight N e e' B p*erased :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) c0.le) (MainMarkedPhysicalErasureCm.weight_nonneg _ _ _ _ _)) erased0
  by_cases native : marked Q r f s xs
  · rw [ite_eq_left native]
    simp only [native,true_and]
    split
    · rename_i fails
      have noAddr : ¬MainMarkedAddressBudgetCm.bad p y M V (mesh N) Q r s := fun a=>fails.1 (Or.inl a)
      have μLo := (lower j deg j1 j6 p2 pcap above active rough hQ hr s adm irr mon bd family big noAddr).1
      obtain ⟨eq,eq',drop,top,room,yLower,yl,yh,eRatio,yv,vy⟩ := levels j j6
      have elo : base N B ≤ e := by
        have baseStop : base N B ≤ stop N := by
          unfold stop base
          apply Nat.ceil_mono
          have n0 : 0 ≤ (FifthWindowCase.timeBits N:ℚ) := Nat.cast_nonneg _
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hi.trans (by norm_num)) n0) (by norm_num)
        change e=levelBits N j at eq
        rw [eq]
        exact baseStop.trans (stock.2.1.trans (stock.2.2 j (by omega)).1)
      let m := population N e B p
      let a := ordinary N e e' B p
      let τ := m*a
      have p0 : 0 < (p:ℝ) := Nat.cast_pos.mpr prime.out.pos
      have m0 : 0 < m := (exp_pos _).trans_le (growth e p elo top prime.out above pcap)
      have M0 := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
      have V0 : 0 < V := Nat.pow_pos (by decide)
      have hlo : (M:ℝ)*V/8 ≤ ((M*V:ℕ):ℝ) := by rw [Nat.cast_mul]; exact div_le_self (by positivity) (by norm_num)
      have H : 2 ≤ anchor N e B p := (shape j j6 p (M*V) (0,V) elo above pcap
        (Nat.mul_pos M0 V0) hlo le_rfl V0 (Nat.zero_le _) (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl).2.1
      have a0 : 0 < a := by
        unfold a ordinary FixedContentBand.dens PhysicalSmoothProjection.density
        rw [Nat.cast_one,div_one]
        have pos : (1:ℝ) ≤ (⌊anchor N e B p⌋₊:ℕ) :=
          Nat.one_le_cast.mpr (Nat.le_floor (by simpa only [Nat.cast_one] using (by norm_num : (1:ℝ) ≤ 2).trans H))
        exact div_pos (SmoothRatios.positive pos) (zero_lt_one.trans_le pos)
      have τ0 : 0 < τ := mul_pos m0 a0
      have hit : constant*τ/4 ≤ erased := by
        change constant*τ ≤ μ at μLo
        linarith only [μLo,fails.2]
      calc
        _ = (4/constant)*weight N e e' B p*(constant*τ/4) := by
          unfold weight
          rw [mul_assoc (p:ℝ)]
          change _=(4/constant)*(1/(p*τ))*(constant*τ/4)
          field_simp [p0.ne',c0.ne',τ0.ne']
        _  ≤  _ := mul_le_mul_of_nonneg_left hit
          (mul_nonneg (div_nonneg (by norm_num) c0.le) (MainMarkedPhysicalErasureCm.weight_nonneg _ _ _ _ _))
    · exact priced0
  · simp only [native,false_and,ite_false,le_refl]

end MainMarkedEarlyParentPaymentCm

#print axioms MainMarkedEarlyParentPaymentCm.reached
