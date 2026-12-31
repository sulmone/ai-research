/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalLaw
public import BitAuxiliaryTrialCursor
public import BitGenusVerifiedHandoff
public import PrintedDovetailRound
import all BitAuxiliaryTrialCursor
import all BitGenusVerifiedHandoff
import all PrintedDovetailRound

@[expose] public section

noncomputable section
namespace Wave3GTerminalScreen

open Filter Finset Real
open FairStoppedSuffix.Reader
open FifthPrintedGateWiring (Report accepts rawChecks globalFactor paid misses)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open scoped Classical Topology

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def score {N : ℕ} (z : Result N Unit) : ℝ := if z.outcome.failedFlag then 0 else 1

def leaf {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q y Y a b : ℕ) (v : ℕ×ℕ) (bad : ℤ) (room : ℕ)
    (children : ℕ → FairStoppedSuffix.Reader (Outcome N Word)) :
    FairStoppedSuffix.Reader (Result N Unit) :=
  ReachedFloorTrialDraft.pointReader N q y Y a b v
    (ReachedFloorTrialDraft.rational rh grh N y a)
    (ReachedFloorTrialDraft.rational rh grh N Y b)
    (fun report => ReachedFloorTrialDraft.childrenReader children room (ordered Y bad report.factors))

/-- This is the actual reached auxiliary point reader, with the
rational and algebraic report targets separate. -/
theorem read_leaf {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (q y Y a b : ℕ) (v : ℕ×ℕ) (bad : ℤ) (room : ℕ)
    (children : ℕ → FairStoppedSuffix.Reader (Outcome N Word)) :
    (leaf rh grh q y Y a b v bad room children).read =
      BitAuxiliaryTrialCursor.point rh grh N q y Y a b v
        (fun report => BitAuxiliaryTrialCursor.children (fun i => (children i).read)
          room (ordered Y bad report.factors)) := by
  exact BitAuxiliaryTrialCursor.point_value rh grh N q y Y a b v _ _
    (fun report => BitAuxiliaryTrialCursor.children_value children _ (fun _ => rfl)
      room (ordered Y bad report.factors))

private theorem leaf_empty {Y a : ℕ} {bad : ℤ} {fs : SmallPart.Factors}
    (good : accepts Y a fs) : ordered Y bad fs=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q mem
  obtain ⟨above, _, k, entry⟩ := MainInternalChildLoop.orderedEntry mem
  exact (not_le_of_gt above) (good.2.1 (q,k) entry).2.1

private def passed (y a : ℕ) (r : Report) : ℝ := if accepts y a r.factors then 1 else 0

private theorem passedFloor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N y a : ℕ)
    (miss : 32*(misses N y a (AuxiliaryExecutedGatePrice.report N y a)).card ≤
       Fintype.card (AuxiliaryExecutedGatePrice.Coins N y)) :
    31/32≤(ReachedFloorTrialDraft.rational rh grh N y a).mean (passed y a) := by
  classical
  let G := AuxiliaryExecutedGatePrice.Coins N y
  let r := AuxiliaryExecutedGatePrice.report N y a
  let bad : Finset G := misses N y a r
  let d := Fintype.card G
  have dp : 0<(d:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos (α:=G))
  rw [ReachedFloorTrialDraft.rational_mean]
  change (31/32:ℝ)≤(∑ g : G,passed y a (r g))/(d:ℝ)
  have fails :
      (∑ g : G, (1-passed y a (r g)))=(bad.card:ℝ) := by
    have eq (g : G) :
        (1-passed y a (r g))=(if ¬paid N y a (r g) then (1:ℝ) else 0) := by
      by_cases h : accepts y a (r g).factors <;>
        simp [passed,paid, r, AuxiliaryExecutedGatePrice.noGlobal,h]
    simp only [eq, ←sum_filter, sum_const,nsmul_eq_mul,mul_one,bad,misses]
  have count : 32*(bad.card:ℝ)≤d := by exact_mod_cast miss
  have e : (d:ℝ)-(∑ g : G,passed y a (r g))=bad.card := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at fails
    exact fails
  apply (le_div_iff₀ dp).mpr
  linarith only [count,e]

private theorem leaf_mean (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N q y Y a b : ℕ) (v : ℕ×ℕ) (bad : ℤ) (room : ℕ)
    (children : ℕ → FairStoppedSuffix.Reader (Outcome N Word)) (raw : rawChecks v) :
    (leaf rh grh q y Y a b v bad room children).mean score =
      (ReachedFloorTrialDraft.rational rh grh N y a).mean (passed y a) *
        (ReachedFloorTrialDraft.rational rh grh N Y b).mean (passed Y b) := by
  let R := ReachedFloorTrialDraft.rational rh grh N y a
  let A := ReachedFloorTrialDraft.rational rh grh N Y b
  let K := fun report : Report =>
    ReachedFloorTrialDraft.childrenReader children room (ordered Y bad report.factors)
  let r := AuxiliaryExecutedGatePrice.report N y a
  let g := AuxiliaryExecutedGatePrice.report N Y b
  have main : (leaf rh grh q y Y a b v bad room children).mean score =
      ReachedProductMeanDraft.avg (fun i : AuxiliaryExecutedGatePrice.Coins N y =>
        (ReachedFloorTrialDraft.afterRat N q y Y a b v (r i) A K).mean score) := by
    change (ReachedFloorTrialDraft.pointReader N q y Y a b v R A K).mean _ = _
    rw [ReachedFloorTrialDraft.pointReader,ite_eq_left raw,mean_bind,ReachedFloorTrialDraft.rational_mean]
    rfl
  rw [main]
  have ratPrice (i : AuxiliaryExecutedGatePrice.Coins N y) :
      (ReachedFloorTrialDraft.afterRat N q y Y a b v (r i) A K).mean score =
        passed y a (r i) * A.mean (passed Y b) := by
    have ratNone : globalFactor N (r i)=none := AuxiliaryExecutedGatePrice.noGlobal N y a i
    by_cases accepted : accepts y a (r i).factors
    · simp only [ReachedFloorTrialDraft.afterRat,ratNone,ne_eq,not_true_eq_false,ite_false,
        accepted,ite_true,mean_bind,passed,one_mul]
      rw [ReachedFloorTrialDraft.rational_mean,ReachedFloorTrialDraft.rational_mean]
      apply congrArg ReachedProductMeanDraft.avg
      funext j
      change (ReachedFloorTrialDraft.afterAlg N q y Y a b v (r i) (g j) K).mean score =
        passed Y b (g j)
      have algNone : globalFactor N (g j)=none := AuxiliaryExecutedGatePrice.noGlobal N Y b j
      by_cases algOk : accepts Y b (g j).factors
      · have empty : ordered Y bad (g j).factors = [] := leaf_empty algOk
        simp [ReachedFloorTrialDraft.afterAlg,algNone,algOk,K,empty,ReachedFloorTrialDraft.childrenReader,
          passed,mean_bind,mean,score,ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,
          raw,ratNone,accepted,FifthRecursiveSourceExecution.sourceCommit,Outcome.failedFlag]
      · simp [ReachedFloorTrialDraft.afterAlg,algNone,algOk,passed,mean,score,
          ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,raw,ratNone,accepted,
          Outcome.failedFlag]
    · simp [ReachedFloorTrialDraft.afterRat,ratNone,accepted,passed,mean,score,
        ReachedFloorTrialDraft.fixed,FifthRecursiveSourceTransaction.point,raw,Outcome.failedFlag]
  simp_rw [ratPrice]
  rw [ReachedFloorTrialDraft.rational_mean rh grh N y a (passed y a)]
  unfold ReachedProductMeanDraft.avg
  rw [←Finset.sum_mul]
  dsimp only [r, A, AuxiliaryExecutedGatePrice.report]
  ring

/-- On two genuine smooth cofactors the exact chronological screen
commits the leaf row with probability at least 15/16. The terminal
algebraic cutoff is also the child threshold, so the child tape is idle. -/
theorem terminal_leaf (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {δ B R : ℝ} (dp : 0<δ) (bp : 0<B) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ q a b bad room v children,
      rawChecks v → a≤N^3 → b≤N^3 →
      SmoothIntervals.smooth (AuxiliaryPrintedScales.alphabet δ R N) a →
      SmoothIntervals.smooth (AuxiliaryPrintedScales.alphabet δ B N) b →
      15/16≤(leaf (N:=N) rh grh q (AuxiliaryPrintedScales.alphabet δ R N)
        (AuxiliaryPrintedScales.alphabet δ B N) a b v bad room children).mean score := by
  have lpp := CantorPointCountFibres.publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)
  have price := AuxiliaryExecutedGatePrice.misses32 rh lpp
  filter_upwards [(AuxiliaryRationalReference.alphTop δ R dp rp).eventually price,
    (AuxiliaryRationalReference.alphTop δ B dp bp).eventually price,eventually_gt_atTop (0:ℕ)]
    with N rat alg np
  intro q a b bad room v children raw ac bc asmooth bsmooth
  let y := AuxiliaryPrintedScales.alphabet δ R N
  let Y := AuxiliaryPrintedScales.alphabet δ B N
  have a0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers asmooth)
  have b0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers bsmooth)
  have rn := passedFloor rh grh N y a (rat N a np a0 ac asmooth)
  have an := passedFloor rh grh N Y b (alg N b np b0 bc bsmooth)
  rw [leaf_mean rh grh N q y Y a b v bad room children raw]
  exact (by norm_num : (15/16:ℝ)≤(31/32)*(31/32)).trans
    (mul_le_mul rn an (by norm_num) ((by norm_num : (0:ℝ)≤31/32).trans rn))

/-- The printed report law only requires divergent cutoffs. This
allows the last Main request to use its dyadic recursion cutoff. -/
theorem terminal_leaf_cut (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {y Y : ℕ → ℕ} (ratTop : Tendsto y atTop atTop) (algTop : Tendsto Y atTop atTop) :
    ∀ᶠ N : ℕ in atTop, ∀ q a b bad room v children,
      rawChecks v → a≤N^3 → b≤N^3 →
      SmoothIntervals.smooth (y N) a → SmoothIntervals.smooth (Y N) b →
      15/16≤(leaf (N:=N) rh grh q (y N) (Y N) a b v bad room children).mean score := by
  have lpp := CantorPointCountFibres.publishedFibres (BitGenusVerifiedHandoff.pointCount rh grh)
  have price := AuxiliaryExecutedGatePrice.misses32 rh lpp
  filter_upwards [ratTop.eventually price,algTop.eventually price,eventually_gt_atTop (0:ℕ)]
    with N rat alg np
  intro q a b bad room v children raw ac bc asmooth bsmooth
  have a0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers asmooth)
  have b0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers bsmooth)
  have rn := passedFloor rh grh N (y N) a (rat N a np a0 ac asmooth)
  have an := passedFloor rh grh N (Y N) b (alg N b np b0 bc bsmooth)
  rw [leaf_mean rh grh N q (y N) (Y N) a b v bad room children raw]
  exact (by norm_num : (15/16:ℝ)≤(31/32)*(31/32)).trans
    (mul_le_mul rn an (by norm_num) ((by norm_num : (0:ℝ)≤31/32).trans rn))

end Wave3GTerminalScreen

#print axioms Wave3GTerminalScreen.read_leaf
#print axioms Wave3GTerminalScreen.terminal_leaf
