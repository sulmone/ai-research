/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAdmittedUnpackCm
public import CofinalScheduleBudgetSplitCm
public import CofinalFixedIndexClosureCm
public import CofinalOversampleProductionObservedCm
public import CofinalOversamplePointwiseCoverageCm
public import CofinalOversampleWordDepthCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePublicBudgetRoomCm

open Filter
open BitYBackend
open CofinalScheduleBudgetSplitCm (publicBudget reserve)
open CofinalOversampleProductionObservedCm (failed returnedWinner earlyPrivateWinner)
open CofinalOversamplePointwiseCoverageCm (failed_no_factor)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 2500000

/-- A reader that consumes `bits` and returns `rest` has consumed at most its
depth, so `bits.length ≤ depth + rest.length`. -/
theorem read_rest_len {α : Type} (r : FairStoppedSuffix.Reader α) (bits : List Bool)
    (a : α) (rest : List Bool) (h : r.read bits = some (a, rest)) :
    bits.length ≤ r.depth + rest.length := by
  induction r generalizing bits with
  | done a0 =>
    simp [FairStoppedSuffix.Reader.read] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | draw l r' ihl ihr =>
    cases bits with
    | nil =>
      simp [FairStoppedSuffix.Reader.read] at h
    | cons b bs =>
      cases b with
      | false =>
        simp only [FairStoppedSuffix.Reader.read] at h
        simp only [List.length_cons, FairStoppedSuffix.Reader.depth]
        have := ihl bs h
        have := Nat.le_max_left l.depth r'.depth
        omega
      | true =>
        simp only [FairStoppedSuffix.Reader.read] at h
        simp only [List.length_cons, FairStoppedSuffix.Reader.depth]
        have := ihr bs h
        have := Nat.le_max_right l.depth r'.depth
        omega

theorem cost_fits_publicBudget_16 {X : ℕ → Type} {b : ℝ} (k : ℕ) (cost : BitYBackend.Cost X)
    (hrate : BitYBackend.Rate b cost) (hstrict : b < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      16 * cost N x ≤ CofinalScheduleBudgetSplitCm.publicBudget k N := by
  have h := CofinalFixedIndexClosureCm.fits (ScheduledNativeClockCm.gen k)
    ((BitYBackend.Rate.c 32).left hrate) hstrict
  filter_upwards [h] with N hN
  intro x
  have hx : 32 * cost N x ≤ ScheduledNativeClockCm.cutoff k N := hN x
  unfold CofinalScheduleBudgetSplitCm.publicBudget CofinalScheduleBudgetSplitCm.reserve
  omega

theorem poly_bits_fits_publicBudget_16 (k d : ℕ)
    (hpos : 0 < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in Filter.atTop,
      16 * (N.size ^ d) ≤ CofinalScheduleBudgetSplitCm.publicBudget k N := by
  let cost : BitYBackend.Cost (fun _ => Unit) := fun N _ => N.size ^ d
  have hrate : BitYBackend.Rate 0 cost :=
    (BitYBackend.Rate.bits (X := fun _ => Unit)).pow d
  have h := cost_fits_publicBudget_16 k cost hrate hpos
  filter_upwards [h] with N hN
  exact hN ()

theorem coefficient_pos_of_clock {privateRates : FixedCofinalParametersCm.Parameters} {z : ℚ}
    {k : ℕ} (hb : (0 : ℝ) < CofinalPrivateSizeRatesCm.B privateRates)
    (hz : 0 < (z : ℝ))
    (hclock : 2 * (RationalBandSpecsCm.value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    0 < CofinalScheduledWinsCm.coefficient k := by
  have hB : CofinalPrivateSizeRatesCm.B privateRates =
      RationalBandSpecsCm.value privateRates.base := rfl
  rw [hB] at hb
  linarith

theorem nativeFault_unpack {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : FixedCofinalParametersCm.Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) (CofinalPrivateSizeRatesCm.B privateRates)
        (CofinalPrivateSizeRatesCm.ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh;
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x) :
    let cg := Link1AcceptedClosure.production_character_grh grh;
    letI : NeZero (u * v) := ⟨pos.ne'⟩;
    (∃ hA afterA,
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) =
          some (.complete hA, afterA) ∧
      s.toAdmitted.fresh ≤ afterA.length) ∧
    ¬ CofinalOversampleProductionObservedCm.returnedWinner column privateRates margin k pos rh cg x ∧
    ¬ CofinalOversampleProductionObservedCm.earlyPrivateWinner privateRates rh cg x := by
  intro cg
  obtain ⟨p, hA, afterA, hscreens, hpub⟩ := hfault
  have hdepth : (CofinalIdealPrivatePrefixCm.screens rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).depth ≤ s.toAdmitted.before := by
    have hpre := CofinalProductionWordDepthCm.prefixes rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
    have hbefore : CofinalProductionWordDepthCm.privateWordDepth rh cg (u * v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) (CofinalPrivateSizeRatesCm.B privateRates)
          (CofinalPrivateSizeRatesCm.ζ privateRates)) = s.toAdmitted.before :=
      s.before_eq.symm
    exact hpre.1.trans (le_of_eq hbefore)
  have hlen : (List.ofFn x.2.2).length ≤
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).depth + afterA.length :=
    read_rest_len _ _ _ _ hscreens
  have hfresh : s.toAdmitted.fresh ≤ afterA.length := by
    have htot : (List.ofFn x.2.2).length = s.toAdmitted.before + s.toAdmitted.fresh := by
      simp
    omega
  refine ⟨⟨hA, afterA, hscreens, hfresh⟩, ?_, ?_⟩
  · intro hwin
    have hseed := CofinalOversampleProductionObservedCm.forward_win column privateRates margin k pos
      rh cg hwin
    have hno := CofinalOversamplePointwiseCoverageCm.failed_no_factor
      (CofinalPrivateSizeRatesCm.B privateRates) (CofinalPrivateSizeRatesCm.ζ privateRates)
      rh cg CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (CofinalOversampleProductionObservedCm.source privateRates k pos)
      (publicBudget k (u * v))
      (CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos)
      ⟨hA, afterA, hscreens, hpub⟩
    exact hno hseed
  · intro hearly
    have hseed := CofinalOversampleProductionObservedCm.forward_early column privateRates margin k pos
      rh cg hearly
    have hno := CofinalOversamplePointwiseCoverageCm.failed_no_factor
      (CofinalPrivateSizeRatesCm.B privateRates) (CofinalPrivateSizeRatesCm.ζ privateRates)
      rh cg CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (CofinalOversampleProductionObservedCm.source privateRates k pos)
      (publicBudget k (u * v))
      (CofinalOversampleProductionObservedCm.privateOut column privateRates margin k pos)
      ⟨hA, afterA, hscreens, hpub⟩
    exact hno hseed

end Wave3GConcretePublicBudgetRoomCm

#print axioms Wave3GConcretePublicBudgetRoomCm.read_rest_len
#print axioms Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16
#print axioms Wave3GConcretePublicBudgetRoomCm.poly_bits_fits_publicBudget_16
#print axioms Wave3GConcretePublicBudgetRoomCm.coefficient_pos_of_clock
#print axioms Wave3GConcretePublicBudgetRoomCm.nativeFault_unpack
