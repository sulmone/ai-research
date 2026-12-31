/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaleBandPlanCm
public import ExactAuxDegreeMountCm
public import Batteries.Tactic.OpenPrivate
import all ScaleBandPlanCm
public import ScaleBandJobCm
import all ScaleBandJobCm

public section

/-! Compile scheduled band frames using the exact auxiliary field height
on the numeric tape. Cutoff rates come from the same saved plan. -/
noncomputable section
namespace ExactAuxBandFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYProbeCount (packList)
open TreeIO (width)
open ScaleBandJobCm (Spec room budget body)
open Stage3NumericMountCm (Query)
open CorrectedRuntimeBandQueueCm (Job)
open private unit evaluated from ScaleBandJobCm
open private width_entry from ScaleBandPlanCm

set_option maxRecDepth 30000
set_option maxHeartbeats 4900000

@[expose] def job (q : Query) (h : ℕ) (a : Spec) : Job :=
  let old := ScaleBandJobCm.job q a
  { old with band := { old.band with height := h } }

@[expose] def jobs (q : Query) (h : ℕ) (xs : List Spec) := xs.map (job q h)

@[expose] def result (q : Query) (h : ℕ) (a : Spec) := RuntimeBandJobFramesCm.Job.tree (job q h a)

@[expose] def geometry (q : Query) (h : ℕ) := T.pair (num q.N) (num h)

theorem one (q : Query) (h : ℕ) (a : Spec) (outer : T) :
    Within body (.pair (.pair (geometry q h) a.tree) outer) (result q h a) (budget (room (q,a))) := by
  let e := T.pair (.pair (geometry q h) a.tree) outer
  have all : Within .arg e (.pair (geometry q h) a.tree) 2 := Within.arg
  have n : Within T.arg.fst.fst e (num q.N) 4 := all.left.left
  have geom : Within T.arg.fst.snd e (num h) 4 := all.left.right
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

@[expose] def input (q : Query) (xs : List Spec) := T.pair (ExactAuxDegreeMountCm.packet q) (ScaleBandPlanCm.specs xs)

@[expose] def output (q : Query) (xs : List Spec) : T :=
  .pair (num q.N) (T.pair (ExactAuxDegreeMountCm.packet q)
    (RunBandPlanCm.jobs (jobs q (ExactAuxDegreeMountCm.height q) xs)))

private def allFrames : T :=
  let header := T.arg.fst
  let coordinates := header.fst.mk header.snd.snd.fst
  let rows := T.app (.lam (BitYFlag.mapBody ScaleBandJobCm.body)) (coordinates.mk T.arg.snd)
  (header.fst.mk (header.mk rows)).mk (.literal (.bit false))

def program : T := .pair allFrames .nil
@[expose] def visits (q : Query) (xs : List Spec) := xs.length * (ScaleBandPlanCm.itemBound q xs + 32) + 80

private theorem list_eq (q : Query) (h : ℕ) (xs : List Spec) : packList (xs.map (result q h)) = RunBandPlanCm.jobs (jobs q h xs) := by
  unfold jobs
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change T.pair (result q h x) (packList (tail.map (result q h))) =
      T.pair (result q h x) (RunBandPlanCm.jobs (tail.map (job q h)))
    rw [ih]

theorem counted (q : Query) (xs : List Spec) :
    Call program (input q xs) (.pair (output q xs) (.bit false)) (visits q xs) := by
  apply Call.body
  let e := TreeIO.frame allFrames (input q xs) .nil
  let h := ExactAuxDegreeMountCm.height q
  have source : Within .arg e (input q xs) 2 := Within.arg
  have geo : Within (T.mk T.arg.fst.fst T.arg.fst.snd.snd.fst) e (geometry q h) 11 :=
    source.left.left.mk source.left.right.right.left
  have rep : RL (fun (a : Spec) t => t = a.tree) xs (ScaleBandPlanCm.specs xs) :=
    BitYSparseMount.represents Spec.tree xs (fun _ => rfl)
  have each : ∀ a ∈ xs, ∀ v, v = a.tree → ∀ ρ,
      Within ScaleBandJobCm.body (.pair (.pair (geometry q h) v) ρ)
        (result q h a) (ScaleBandPlanCm.itemBound q xs) := by
    intro a found v same ρ
    subst v
    have le := width_entry xs a found
    apply (one q h a ρ).mono
    apply ScaleBandJobCm.budget_mono
    change width (T.pair (ScaleBandJobCm.geometry q) a.tree) ≤
      width (ScaleBandJobCm.geometry q) + width (ScaleBandPlanCm.specs xs) + 1
    rw [TreeIO.pair_width]
    omega
  have rows := BitYFlag.map_run (p := ScaleBandJobCm.body) (result q h) xs rep
    (ScaleBandPlanCm.itemBound q xs) each e
  rw [list_eq q h xs] at rows
  have built := Within.app Within.lam (geo.mk source.right) rows
  exact ((source.left.left.mk (source.left.mk built)).mk Within.literal).mono (by unfold visits; omega)

theorem run (q : Query) (xs : List Spec) :
    (TreeIO.body program).Exec (TreeIO.state (input q xs) true) (TreeIO.state (output q xs) false)
      (TreeIO.bill program (input q xs) (output q xs) false (visits q xs)) :=
  TreeIO.one (counted q xs)

end ExactAuxBandFramesCm

#print axioms ExactAuxBandFramesCm.run
