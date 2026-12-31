/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RuntimeBandJobFramesCm
public import Stage3NumericMountCm
import all Stage3NumericMountCm
import all RuntimeBandJobFramesCm

public section

/-! Apply the checked integer cutoff to rational band coefficients
and use the actual Stage 3 height for the window. -/
noncomputable section
namespace ScaleBandJobCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (width)
open Stage3NumericMountCm (Query)
open CompactSourceTemplateCm (Window)
open CorrectedRuntimeBandQueueCm (Job)

set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

structure Coefficient where
  numerator : ℕ
  denominator : ℕ
  positive : 0 < denominator
  bounded : numerator ≤ 3 * denominator

@[expose] def Coefficient.tree (x : Coefficient) := T.pair (num x.numerator) (num x.denominator)

@[expose] def Coefficient.cutoff (x : Coefficient) (N : ℕ) :=
  ScheduledThresholdCm.cutoff N x.numerator x.denominator

theorem Coefficient.exact (x : Coefficient) (N : ℕ) :
    x.cutoff N = LatePrivateCutoffs.units
      (ScheduledThresholdCm.coefficient x.numerator x.denominator) N :=
  ScheduledThresholdCm.cutoff_eq N x.numerator x.denominator x.positive

structure Spec where
  targetLower : Coefficient
  targetUpper : Coefficient
  sourceSpan : Coefficient
  bulkSpan : Coefficient
  rational : Coefficient
  algebraicLower : Coefficient
  algebraicUpper : Coefficient
  base : Coefficient
  fast : Bool

@[expose] def Spec.tree (a : Spec) : T :=
  .pair (.pair a.targetLower.tree a.targetUpper.tree)
    (.pair (.pair a.sourceSpan.tree a.bulkSpan.tree)
      (.pair (.pair a.rational.tree a.base.tree)
        (.pair (.pair a.algebraicLower.tree a.algebraicUpper.tree) (.bit a.fast))))

@[expose] def geometry (q : Query) : T := .pair (num q.N) (num (Stage3NumericMountCm.height q))

@[expose] def job (q : Query) (a : Spec) : Job :=
  ⟨a.targetLower.cutoff q.N, a.targetUpper.cutoff q.N,
    ⟨0, Stage3NumericMountCm.height q, a.sourceSpan.cutoff q.N, a.bulkSpan.cutoff q.N,
      a.rational.cutoff q.N, a.algebraicLower.cutoff q.N, a.algebraicUpper.cutoff q.N,
      a.base.cutoff q.N, a.fast⟩⟩

abbrev Input := Query × Spec

@[expose] def input (a : Input) : T := .pair (geometry a.1) a.2.tree

@[expose] def room (a : Input) : ℕ := width (input a)

@[expose] def result (a : Input) : T := RuntimeBandJobFramesCm.Job.tree (job a.1 a.2)

private structure CutoffInput where
  q : Query
  coeff : Coefficient

private def cutInput (x : CutoffInput) : T := .pair (num x.q.N) x.coeff.tree

private def cutWidth (x : CutoffInput) := width (cutInput x)

private theorem cutoffFast : Num cutInput cutWidth (fun x => x.coeff.cutoff x.q.N) := by
  have raw : Fast cutInput cutWidth cutInput := Fast.input
  have fits : Small cutWidth (fun x => width (cutInput x)) := Small.scale
  have N : Num cutInput cutWidth (fun x => x.q.N) := by_width raw.left (fitL fits)
  have a : Num cutInput cutWidth (fun x => x.coeff.numerator) := by_width raw.right.left (fitL (fitR fits))
  have b : Num cutInput cutWidth (fun x => x.coeff.denominator) := by_width raw.right.right (fitR (fitR fits))
  exact ScheduledThresholdCm.fast N a b (fun x => x.q.positive)
    (fun x => x.coeff.positive) (fun x => x.coeff.bounded)

private def cutoffBody : T := BitYSeed.body cutoffFast.fast

private def cut (coeff : T) : T :=
  .app (.literal (.pair cutoffBody .nil)) (.mk T.arg.fst.fst coeff)

def body : T :=
  let a := T.arg.snd
  let limits := a.fst
  let span := a.snd.fst
  let rational := a.snd.snd.fst
  let ideal := a.snd.snd.snd.fst
  .mk (.mk (cut limits.fst) (cut limits.snd))
    (.mk T.arg.fst.snd
      (.mk (cut span.fst) (.mk (cut span.snd) (.mk (cut rational.fst)
        (.mk (cut ideal.fst) (.mk (cut ideal.snd) (.mk (cut rational.snd) a.snd.snd.snd.snd)))))))

private def unit (w : ℕ) := (w + 2) ^ BitYSeed.exp cutoffFast.fast + 30

def budget (w : ℕ) := 8 * unit w + 20

theorem budget_mono {w W : ℕ} (h : w ≤ W) : budget w ≤ budget W := by
  have size : (w + 2) ^ BitYSeed.exp cutoffFast.fast ≤ (W + 2) ^ BitYSeed.exp cutoffFast.fast :=
    Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _
  unfold budget unit
  omega

private theorem bound_view (q : Query) (a : Spec) (x : Coefficient)
    (fits : width x.tree ≤ width a.tree) :
    cutWidth ⟨q,x⟩ ≤ room (q,a) := by
  simp only [cutWidth, cutInput, room, input, geometry, TreeIO.pair_width]
  omega

private theorem evaluated (q : Query) (a : Spec) (x : Coefficient) (coeff ρ : T) {fee : ℕ}
    (atN : Within T.arg.fst.fst ρ (num q.N) 4)
    (read : Within coeff ρ x.tree fee) (small : fee ≤ 8) (fits : width x.tree ≤ width a.tree) :
    Within (cut coeff) ρ (num (x.cutoff q.N)) (unit (room (q,a))) := by
  have value := BitYSeed.priced cutoffFast.fast ⟨q,x⟩ (.pair cutoffBody .nil)
  have h := Within.app Within.literal (atN.mk read) value
  have upper := Nat.pow_le_pow_left (Nat.add_le_add_right (bound_view q a x fits) 2)
    (BitYSeed.exp cutoffFast.fast)
  exact h.mono (by unfold unit; omega)

theorem counted (q : Query) (a : Spec) (outer : T) :
    Within body (.pair (input (q,a)) outer) (result (q,a)) (budget (room (q,a))) := by
  let e := T.pair (input (q,a)) outer
  have all : Within .arg e (input (q,a)) 2 := Within.arg
  have n : Within T.arg.fst.fst e (num q.N) 4 := all.left.left
  have geom : Within T.arg.fst.snd e (num (Stage3NumericMountCm.height q)) 4 := all.left.right
  have raw : Within T.arg.snd e a.tree 3 := all.right
  have lo := evaluated q a a.targetLower _ _ n raw.left.left (by decide) (by simp [Spec.tree]; omega)
  have hi := evaluated q a a.targetUpper _ _ n raw.left.right (by decide) (by simp [Spec.tree]; omega)
  have source := evaluated q a a.sourceSpan _ _ n raw.right.left.left (by decide) (by simp [Spec.tree]; omega)
  have bulk := evaluated q a a.bulkSpan _ _ n raw.right.left.right (by decide) (by simp [Spec.tree]; omega)
  have rational := evaluated q a a.rational _ _ n raw.right.right.left.left (by decide) (by simp [Spec.tree]; omega)
  have base := evaluated q a a.base _ _ n raw.right.right.left.right (by decide) (by simp [Spec.tree]; omega)
  have alo := evaluated q a a.algebraicLower _ _ n raw.right.right.right.left.left (by decide) (by simp [Spec.tree]; omega)
  have ahi := evaluated q a a.algebraicUpper _ _ n raw.right.right.right.left.right (by decide) (by simp [Spec.tree]; omega)
  have flag : Within T.arg.snd.snd.snd.snd.snd e (.bit a.fast) 7 := raw.right.right.right.right
  have window := geom.mk (source.mk (bulk.mk (rational.mk (alo.mk (ahi.mk (base.mk flag))))))
  exact ((lo.mk hi).mk window).mono (by unfold budget; omega)

/-- The code implements the indicated rational coefficients. Matching
the source and bulk spans to a particular strip theorem remains a
premise about the chosen coefficients. -/
theorem exact_height (q : Query) (a : Spec) :
    (job q a).band.height =
      AuxiliaryPrintedScales.height ((q.degreeNumerator : ℝ) / q.degreeDenominator) q.N :=
  (Stage3NumericMountCm.exact_geometry q).2

end ScaleBandJobCm

#print axioms ScaleBandJobCm.counted
#print axioms ScaleBandJobCm.exact_height
