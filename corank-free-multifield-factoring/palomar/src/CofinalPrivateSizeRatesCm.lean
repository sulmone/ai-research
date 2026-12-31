/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateCompletedOuterRateCm
public import FixedCofinalParametersCm
public import ScheduledNativeClockCm

public section

/-! Instantiate the outer private rates at the actual numerical cofinal
plan and selected packed clock, whose rates are constant in the modulus. -/
noncomputable section
namespace CofinalPrivateSizeRatesCm

open BitTape BitXCode BitYBackend Filter IntegerInputScales
open ScheduledNativeClockCm (cutoff gen)
open FixedCofinalParametersCm (Parameters privateQuery)
open PrivateArrayQuotaMountCm (raw target)
open Wave3GPrivateTenCenteredVisit (rawRate)
open scoped Topology

set_option maxRecDepth 35000
set_option maxHeartbeats 6300000

@[expose] def B (p : Parameters) := ScheduledThresholdCm.coefficient p.base.numerator p.base.denominator
@[expose] def ζ (p : Parameters) := ScheduledThresholdCm.coefficient p.slack.numerator p.slack.denominator

@[expose] def data (p : Parameters) (knobs probe rest : T) (k padding N : ℕ) (positive : 0 < N) :
    NumericPrivateOuterRateCm.Data :=
  ⟨privateQuery p N positive,knobs,probe,rest,padding,cutoff k N⟩

private theorem units_rate {X : ℕ → Type} {b : ℚ} (positive : (0 : ℝ) < b) :
    Rate (X := X) (b : ℝ) (fun N _ => LatePrivateCutoffs.units b N) := by
  refine ⟨positive.le,fun slack hs => ?_⟩
  have limit := (LatePrivateCutoffs.units_limit positive).eventually
    (gt_mem_nhds (show (b : ℝ) < (b : ℝ)+slack by linarith))
  filter_upwards [limit,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N upper time
  intro _
  have p : 0 < (LatePrivateCutoffs.units b N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact (Real.log_le_iff_le_exp p).mp ((div_lt_iff₀ time).mp upper).le

private theorem cutoff_rate {X : ℕ → Type} (k : ℕ) :
    Rate (X := X) (BitYCutoffCm.coefficient (gen k) : ℝ) (fun N _ => cutoff k N) := by
  have positive := BitYCutoffCm.coefficient_positive (gen k)
  refine ⟨positive.le,fun slack hs=>?_⟩
  filter_upwards [BitYCutoff.upper (BitYCutoffCm.f_pos (gen k)) (BitYCutoffCm.f_limit (gen k))
    (lt_add_of_pos_right _ hs)] with N paid
  exact fun _=>paid

theorem raw_rate {X : ℕ → Type} (p : Parameters) (positive : ∀ N, X N → 0 < N)
    (ratePositive : (0 : ℝ) < rawRate (B p) (ζ p)) :
    Rate (X := X) (rawRate (B p) (ζ p) : ℝ) (fun N x => raw (privateQuery p N (positive N x))) := by
  apply (units_rate (X := X) ratePositive).mono
  exact Eventually.of_forall fun N x => by
    rw [PrivateArrayQuotaMountCm.raw_eq]
    exact le_rfl

theorem target_rate {X : ℕ → Type} (p : Parameters) (positive : ∀ N, X N → 0 < N)
    (basePositive : (0 : ℝ) < B p) :
    Rate (X := X) (B p : ℝ) (fun N x => target (privateQuery p N (positive N x))) := by
  apply (((Rate.c 64).left (units_rate (X := X) basePositive))).mono
  exact Eventually.of_forall fun N x => by
    change 64 * ScheduledThresholdCm.cutoff N p.base.numerator p.base.denominator ≤ _
    rw [ScheduledThresholdCm.cutoff_eq _ _ _ p.base.positive]
    exact le_rfl

theorem width_rate {X : ℕ → Type} (p : Parameters) (knobs probe rest : T) (k padding : ℕ)
    (positive : ∀ N, X N → 0 < N) (basePositive : (0 : ℝ) < B p)
    (rawPositive : (0 : ℝ) < rawRate (B p) (ζ p)) :
    Rate (X := X) 0 (fun N x => (data p knobs probe rest k padding N (positive N x)).base) := by
  let reference := data p knobs probe rest k padding 1 (by decide)
  let c := Rate.c (X := X)
  have query : Rate (X := X) 0 (fun N x => PrivateArrayQuotaMountCm.room (privateQuery p N (positive N x))) :=
    ((((Rate.bits.add (c p.base.numerator.size)).add (c p.base.denominator.size)).add (c p.slack.numerator.size)).add
      (c p.slack.denominator.size))
  have planWidth : Rate (X := X) 0 (fun N x => TreeIO.width (data p knobs probe rest k padding N (positive N x)).plan) :=
    c (TreeIO.width reference.plan)
  have indexWidth : Rate (X := X) 0 (fun N x => (data p knobs probe rest k padding N (positive N x)).index.size) := by
    have price := ((c (2*(EnumeratedScheduleCm.index reference.plan padding).size)).add (cutoff_rate (X := X) k).size).add (c 2)
    change Rate (X:=X) 0 (fun N _=>(NumericPrivatePlanBillCm.Decode.packedIndex reference.plan padding (cutoff k N)).size)
    simpa only [NumericPrivatePlanBillCm.Decode.packedIndex,BitYBatch.size_pack] using price
  have sizes := (query.add (raw_rate p positive rawPositive).size).add (target_rate p positive basePositive).size
  exact (sizes.add planWidth).add indexWidth

structure Completed (p : Parameters) (N : ℕ) where
  positive : 0 < N
  seed : KalaiClassLaw.Reduced N
  visits : List (ScheduledPrivateTraceCm.Visit seed)
  length : visits.length ≤ raw (privateQuery p N positive)

@[expose] def completed (p : Parameters) (knobs probe rest : T) (k padding N : ℕ) (witness : Completed p N) :
    NumericPrivateCompletedOuterRateCm.Data :=
  ⟨data p knobs probe rest k padding N witness.positive,witness.seed,witness.visits,witness.length⟩

theorem completed_rate (p : Parameters) (knobs probe rest : T) (k padding : ℕ)
    (basePositive : (0 : ℝ) < B p) (slackPositive : (0 : ℝ) < ζ p) :
    Rate (X := Completed p) (rawRate (B p) (ζ p) : ℝ)
      (fun N x => NumericPrivateCompletedOuterRateCm.cost (completed p knobs probe rest k padding N x)) := by
  have rawPositive : (0 : ℝ) < rawRate (B p) (ζ p) := by unfold rawRate; push_cast; linarith only [basePositive,slackPositive]
  have wider : (B p : ℝ) ≤ rawRate (B p) (ζ p) := by unfold rawRate; push_cast; linarith only [slackPositive]
  let positive := fun (N : ℕ) (witness : Completed p N) => witness.positive
  exact NumericPrivateCompletedOuterRateCm.rate (completed p knobs probe rest k padding) (fun _ _=>rfl)
    (width_rate p knobs probe rest k padding positive basePositive rawPositive)
    (raw_rate p positive rawPositive) ((target_rate p positive basePositive).widen wider)

end CofinalPrivateSizeRatesCm

#print axioms CofinalPrivateSizeRatesCm.raw_rate
#print axioms CofinalPrivateSizeRatesCm.target_rate
#print axioms CofinalPrivateSizeRatesCm.width_rate
#print axioms CofinalPrivateSizeRatesCm.completed_rate
