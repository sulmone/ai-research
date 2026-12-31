/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GeneratedScheduleIndexCm
public import CofinalCommonBaseCm
public import BatchPriceBudgetCm

@[expose] public section

/-! Choose the clock generation before the rational plan. Its certified
positive gap over C_m buys both the common-base margin and room to pay
the measured winning trace. Padding does not consume either margin. -/
noncomputable section
namespace CofinalGeneratedRoomCm

open BitTape BitXCode Filter Real Coppersmith CoppersmithUnaryPeeling IntegerInputScales
open BitYBackend (Cost Rate)
open FixedCofinalParametersCm (Parameters)
open CofinalCommonBaseCm (carriesWithBase)
open RationalBandSpecsCm (value)
open AuxiliaryPrintedScales (alphabet)
open scoped Topology

set_option maxRecDepth 27500
set_option maxHeartbeats 5400000

structure Room (slack : ℝ) (g : ℕ) where
  parameters : Parameters
  narrow : ℚ
  common : ℚ
  auxiliaryCount : ℚ
  algebraic : ℚ
  margin : ℝ
  reserve : ℝ
  chain : List RationalPeelingPlanCm.Step
  narrowLower : b_copp < (narrow : ℝ)
  wider : (narrow : ℝ) < common
  commonCap : (common : ℝ) ≤ 24/25
  marginPos : 0 < margin
  reservePos : 0 < reserve
  valid : PeelingChainValidAt narrow kappa_u eta_copp margin (chain.map RationalPeelingPlanCm.Step.real)
    narrow (103/100)
  baseValue : value parameters.base=common
  countValue : value parameters.auxiliaryCount=auxiliaryCount
  algebraicValue : value parameters.algebraic=algebraic
  countLow : eta_copp-3*margin/8 < (auxiliaryCount : ℝ)
  countHigh : (auxiliaryCount : ℝ) < eta_copp-margin/4
  algebraicLow : narrow-eta_copp < (algebraic : ℝ)
  algebraicHigh : (algebraic : ℝ)+(auxiliaryCount : ℝ) < narrow-margin/8
  encoded : List.Forall₂ (carriesWithBase narrow algebraic parameters.base) chain.reverse parameters.descending
  contained : ∀ᶠ N : ℕ in atTop,alphabet kappa_u narrow N≤LatePrivateCutoffs.units common N
  room : 2*(common : ℝ)+reserve < (BitYCutoffCm.coefficient g : ℝ)
  rate : (BitYCutoffCm.coefficient g : ℝ) < C_m+slack/4

def Room.plan {slack : ℝ} {g : ℕ} (r : Room slack g) : T := CofinalCommonBaseCm.plan r.parameters

def Room.workRate {slack : ℝ} {g : ℕ} (r : Room slack g) : ℝ := 2*(r.common : ℝ)+r.reserve

/-- The lower dyadic gap at a chosen generation is already certified.
Choose the rational common base with a strict reserve below that gap. -/
theorem at_generation (slack : ℝ) (positive : 0<slack) (g : ℕ)
    (rate : (BitYCutoffCm.coefficient g : ℝ)<C_m+slack/4) : Nonempty (Room slack g) := by
  let gap := (BitYCutoffCm.coefficient g : ℝ)-C_m
  have gapPos : 0<gap := by
    have h := (BitYCutoffCm.coefficient_bounds g).1
    have error : 0<(16:ℝ)/2^(g+10) := by positivity
    dsimp only [gap]
    linarith only [h,error]
  let request := min slack (2*gap)
  have requestPos : 0<request := lt_min positive (mul_pos (by norm_num) gapPos)
  obtain ⟨params,B,B',eta,A,margin,steps,lo,wider,upper,cap,mp,chain,base,count,alg,
    countLo,countHi,algLo,algHi,encoded,contained⟩ := CofinalCommonBaseCm.exists_plan request requestPos
  have clockRoom : 2*(B':ℝ)+gap/4<(BitYCutoffCm.coefficient g : ℝ) := by
    have requested : request≤2*gap := min_le_right _ _
    dsimp only [gap] at requested gapPos ⊢
    linarith only [upper,requested,gapPos]
  exact ⟨⟨params,B,B',eta,A,margin,gap/4,steps,lo,wider,cap,mp,by positivity,chain,base,count,alg,
    countLo,countHi,algLo,algHi,encoded,contained,clockRoom,rate⟩⟩

theorem exists_plan (slack : ℝ) (positive : 0<slack) : ∃ g : ℕ,Nonempty (Room slack g) := by
  obtain ⟨g,rate⟩ := (BitYCutoffCm.coefficient_eventually (slack/4) (by positivity)).exists
  exact ⟨g,at_generation slack positive g rate⟩

/-- The same chosen plan admits arbitrarily large executable indices
with both strict rate comparisons at the actual clock coefficient. -/
theorem Room.cofinal_for {slack : ℝ} {g : ℕ} (r : Room slack g) (literal : T) :
    ∃ᶠ k : ℕ in atTop, ∃ padding, k=EnumeratedScheduleCm.index literal padding ∧
      GeneratedScheduleIndexCm.generation k=g ∧
      r.workRate < (GeneratedScheduleIndexCm.coefficient k : ℝ) ∧
      (GeneratedScheduleIndexCm.coefficient k : ℝ) < C_m+slack/4 := by
  exact (GeneratedScheduleIndexCm.cofinal_fixed literal g).mono (fun k h=>by
    obtain ⟨pad,selected,same⟩ := h
    refine ⟨pad,selected,same,?_,?_⟩
    · simpa only [Room.workRate,GeneratedScheduleIndexCm.coefficient,same] using r.room
    · simpa only [GeneratedScheduleIndexCm.coefficient,same] using r.rate)

theorem Room.cofinal {slack : ℝ} {g : ℕ} (r : Room slack g) :
    ∃ᶠ k : ℕ in atTop, ∃ padding, k=EnumeratedScheduleCm.index r.plan padding ∧
      GeneratedScheduleIndexCm.generation k=g ∧
      r.workRate < (GeneratedScheduleIndexCm.coefficient k : ℝ) ∧
      (GeneratedScheduleIndexCm.coefficient k : ℝ) < C_m+slack/4 :=
  r.cofinal_for r.plan

/-- Fitting the reached native work still requires its actual rate. The
new clock supplies the strict comparison for that rate at this index. -/
theorem Room.fits {X : ℕ→Type} {slack : ℝ} {g k : ℕ} (r : Room slack g)
    (atGeneration : GeneratedScheduleIndexCm.generation k=g) {work : Cost X}
    (rate : Rate r.workRate work) :
    ∀ᶠ N : ℕ in atTop,∀ x : X N,work N x≤GeneratedScheduleIndexCm.fuel k N := by
  have above : r.workRate < (GeneratedScheduleIndexCm.coefficient k : ℝ) := by
    simpa only [Room.workRate,GeneratedScheduleIndexCm.coefficient,atGeneration] using r.room
  let extra := ((GeneratedScheduleIndexCm.coefficient k : ℝ)-r.workRate)/2
  have extraPos : 0<extra := half_pos (sub_pos.mpr above)
  have strict : r.workRate+extra < (GeneratedScheduleIndexCm.coefficient k : ℝ) := by
    dsimp only [extra]
    linarith only [above]
  have budget := BitYCutoff.lower (GeneratedScheduleIndexCm.fuel_pos k)
    (GeneratedScheduleIndexCm.fuel_limit k) strict
  filter_upwards [rate.bound extra extraPos,budget] with N native fuel
  intro x
  exact_mod_cast (native x).trans fuel

end CofinalGeneratedRoomCm

#print axioms CofinalGeneratedRoomCm.at_generation
#print axioms CofinalGeneratedRoomCm.exists_plan
#print axioms CofinalGeneratedRoomCm.Room.cofinal
#print axioms CofinalGeneratedRoomCm.Room.fits
