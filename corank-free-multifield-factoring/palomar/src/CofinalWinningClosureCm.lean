/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedClosureCm
public import NumericPrivateClassLawCm
public import ReachedCensoredExecCm
public import BoundedPhaseLawCm
public import Batteries.Tactic.OpenPrivate
import all CompiledBatchCm
import all BoundedBatchCm
import all BatchFailureCoverageCm

@[expose] public section

/-! Transport successful ideal outcomes to the physical batch before
using the retry panel. Unsuccessful prefixes require no replay receipt. -/
noncomputable section
namespace CofinalWinningClosureCm

open BitTape BitXCode Filter Real IntegerInputScales MeasureTheory Coppersmith
open AdaptiveClassDraw (Plan ideal score)
open KalaiClassLaw (Reduced)
open FairStoppedSuffix FairStoppedSuffix.Reader
open private primeTest from CompiledBatchCm
open scoped BigOperators

set_option maxRecDepth 36000
set_option maxHeartbeats 6600000

def success (C : BoundedBatchCm.Checked) (N k : ℕ) : Set Stream :=
  {w | (C.batch.out N k w).isSome = true}

theorem accepts (C : BoundedBatchCm.Checked) (N k : ℕ) (w : Stream)
    {out : Store (BoundedBatchCm.Internal C.raw) Cell} {used : List Bool} {work : ℕ}
    (ran : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (BoundedBatchCm.input N k))
      C.raw.done out used work)
    (fits : work≤BitYCutoffCm.f k N) (cover : Draw.Covers w 0 used)
    (safe : (C.value out).isSome=true) : w∈success C N k := by
  obtain ⟨_,seen⟩ := ReachedCensoredExecCm.reached C.raw.stopped ran fits w cover
  change (if (BoundedPhaseLawCm.seen C N k w).control=C.raw.done then
    C.value (BoundedPhaseLawCm.seen C N k w).tapes else none).isSome=true
  unfold BoundedPhaseLawCm.seen
  rw [seen]
  simpa using safe

private theorem cylinder_subset {fuel : ℕ} (s : Finset (Fin fuel→Bool))
    (target : Set Stream) (included : ∀ x∈s,BitZFair.part x ⊆ target) :
    ((s.card:ℝ)*(1/2:ℝ)^fuel)≤BitZFair.law.real target := by
  let union : Set Stream := ⋃ x∈s,BitZFair.part x
  have sub : union⊆target := by
    intro w hw
    obtain ⟨x,h,mem⟩ := Set.mem_iUnion₂.mp hw
    exact included x h mem
  have separate : (s : Set (Fin fuel→Bool)).PairwiseDisjoint BitZFair.part := by
    intro a _ b _ different
    apply Set.disjoint_left.mpr
    intro w wa wb
    exact different ((show BitZFair.cut fuel w=a from wa).symm.trans wb)
  have exactMass : BitZFair.law.real union=((s.card:ℝ)*(1/2:ℝ)^fuel) := by
    unfold union
    rw [measureReal_biUnion_finset separate (fun x _=>BitZFair.measurable_part x)]
    simp [BitZFair.mass]
  rw [←exactMass]
  exact measureReal_mono sub (measure_ne_top _ _)

def Replay (C : BoundedBatchCm.Checked) (N k : ℕ) (bits : List Bool) : Prop :=
  ∃ (out : Store (BoundedBatchCm.Internal C.raw) Cell) (used unused : List Bool) (work : ℕ),
    bits=used++unused ∧ work≤BitYCutoffCm.f k N ∧ (C.value out).isSome=true ∧
    Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (BoundedBatchCm.input N k))
      C.raw.done out used work

theorem uniform_wins (C : BoundedBatchCm.Checked) (N k fuel : ℕ)
    (accept : List Bool→Bool)
    (replay : ∀ x : Fin fuel→Bool,accept (List.ofFn x)=true → Replay C N k (List.ofFn x)) :
    uniform fuel (fun bits=>score (accept bits))≤C.batch.engine.chance N k := by
  classical
  let s := (Finset.univ : Finset (Fin fuel→Bool)).filter (fun x=>accept (List.ofFn x)=true)
  have each (x : Fin fuel→Bool) (h : x∈s) : BitZFair.part x⊆success C N k := by
    intro w hw
    obtain ⟨out,used,unused,work,bits,clock,hit,ran⟩ := replay x (Finset.mem_filter.mp h).2
    have covers : Draw.Covers w 0 (List.ofFn x) := (Fair.covers_ofFn w 0 x).2 (by
      have eq : BitZFair.cut fuel w=x := hw
      have drop : Fair.drop 0 w=w := by
        funext i
        simp [Fair.drop]
      rwa [drop])
    rw [bits] at covers
    exact accepts C N k w ran clock (Draw.covers_append.mp covers).1 hit
  have count : (∑ x : Fin fuel→Bool,score (accept (List.ofFn x)))=(s.card:ℝ) := by
    have indicator (x : Fin fuel→Bool) : score (accept (List.ofFn x))=
        if accept (List.ofFn x)=true then (1:ℝ) else 0 := by
      cases accept (List.ofFn x) <;> rfl
    simp only [indicator,s,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change _≤BitZFair.law.real (success C N k)
  rw [←BitZFair.sum_uniform,count,mul_comm]
  exact cylinder_subset s _ each

theorem certain (C : BoundedBatchCm.Checked) (N k : ℕ) (replay : Replay C N k []) :
    1≤C.batch.engine.chance N k := by
  have paid := uniform_wins C N k 0 (fun _=>true) (fun x _=>by
    have empty : List.ofFn x=[] := List.length_eq_zero_iff.mp (by simp)
    simpa only [empty] using replay)
  simpa [uniform,score] using paid

theorem physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → 3≤KalaiOuterAcceptance.scale N →
      ∀ (C : BoundedBatchCm.Checked) (k raw minFuel : ℕ) (tree : Plan (Reduced N) (raw+1)),
        (∀ fuel, minFuel≤fuel → ∀ x : Fin fuel→Bool,
          (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree (List.ofFn x)).1=true →
            Replay C N k (List.ofFn x)) →
        (3/4:ℝ)*ideal tree≤C.batch.engine.chance N k := by
  filter_upwards [NumericPrivateClassLawCm.retention rh grh] with N retained
  intro odd large C k raw minFuel tree replay
  obtain ⟨bound,mass⟩ := retained odd large raw tree
  let fuel := max bound minFuel
  exact (mass fuel (le_max_left _ _)).trans
    (uniform_wins C N k fuel _ (replay fuel (le_max_right _ _)))

def debit (C : BoundedBatchCm.Checked) (slack : ℝ) (k : ℕ) : Prop :=
  ∃ weight : ℝ,0<weight ∧ ∀ᶠ N : ℕ in atTop,
    NativeLiteralPrimeTest.test N=false → weight*exp (-(slack/2)*H N)≤C.batch.engine.chance N k

theorem debit_of_plan (C : BoundedBatchCm.Checked) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (slack weight : ℝ) (positive : 0<slack) (wt : 0<weight) (k : ℕ)
    (oddWins : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → Odd N →
      3≤KalaiOuterAcceptance.scale N ∧
      ∃ (raw fuel : ℕ) (tree : Plan (Reduced N) (raw+1)),
        weight*exp (-(slack/2)*H N) ≤ ideal tree ∧
        ∀ m, fuel ≤ m → ∀ x : Fin m→Bool,
          (AdaptiveClassTape.execute (NumericPrivateDrawCm.cursor rh grh raw N) tree (List.ofFn x)).1=true →
            Replay C N k (List.ofFn x))
    (evenWins : ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N=false → ¬Odd N → Replay C N k []) :
    debit C slack k := by
  let kept : ℝ := min 1 ((3/4:ℝ)*weight)
  refine ⟨kept,lt_min zero_lt_one (mul_pos (by norm_num) wt),?_⟩
  filter_upwards [oddWins,evenWins,physical rh grh,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N oddWin evenWin retain nonnegative
  intro composite
  by_cases odd : Odd N
  · obtain ⟨large,raw,fuel,tree,floor,replay⟩ := oddWin composite odd
    have scaled := mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ)≤3/4)
    rw [←mul_assoc] at scaled
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans scaled).trans
      (retain odd large C k raw fuel tree replay)
  · have exponent : exp (-(slack/2)*H N)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) nonnegative)
    exact (((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
      (by simpa only [one_mul] using exponent))).trans (certain C N k (evenWin composite odd))

theorem challenge (C : BoundedBatchCm.Checked) (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    (paid : ∀ slack : ℝ,0<slack → ∃ plan : T,∀ᶠ padding : ℕ in atTop,
      debit C slack (EnumeratedScheduleCm.index plan padding)) : ChallengeShapeAudit.CoppersmithGoal := by
  let P := C.batch.engine
  have primality := primeTest rh grh
  apply OneNorm.coppersmith_statement_matches_challenge_shape.mp
  obtain ⟨d,clock⟩ := C.batch.retry_clock rh grh
  apply OneNorm.coppersmith_of_scheduled_success (NodeCm.block P) (PanelCm.probability P)
    (fun N large=>PanelCm.positive P large (primality N)) d clock
  intro slack positive
  obtain ⟨plan,schedule⟩ := paid slack positive
  obtain ⟨k,kpos,budget,weight,wt,trials⟩ := EnumeratedClosureCm.late plan slack positive schedule
  have rate := PanelRetryClosureCm.eventual_gate_floor P k positive wt budget trials
  refine ⟨min 1 (weight/2),lt_min zero_lt_one (by positivity),?_⟩
  filter_upwards [rate,eventually_gt_atTop (0:ℕ),eventually_ge_atTop (2^k : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N h pos enough scale
  have mass : exp (-(C_m+slack)*H N)≤1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg Coppersmith.C_m_pos.le positive.le)) scale)
  cases primal : NativeLiteralPrimeTest.test N with
  | true =>
    rw [PanelCm.prob_prime P pos primal]
    have bound := mul_le_mul_of_nonneg_right (min_le_left 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le
    rw [one_mul] at bound
    exact bound.trans mass
  | false =>
    have inside : k<Panel.count N := (Nat.lt_size.mpr enough).trans (Nat.lt_size_self _)
    have floor := h primal
    have same : 2*b_copp=C_m := by unfold b_copp;ring
    rw [same] at floor
    exact ((mul_le_mul_of_nonneg_right (min_le_right 1 (weight/2))
      (Real.exp_pos (-(C_m+slack)*H N)).le).trans floor).trans
      (PanelCm.selected P pos primal kpos inside)

end CofinalWinningClosureCm

#print axioms CofinalWinningClosureCm.physical
#print axioms CofinalWinningClosureCm.debit_of_plan
#print axioms CofinalWinningClosureCm.challenge
