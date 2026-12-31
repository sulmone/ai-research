/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaleBandJobCm
public import RunBandPlanCm
public import Batteries.Tactic.OpenPrivate
import all RunBandPlanCm

public section

/-! Evaluate a finite ordered rational band plan for the decoded N,
and pass its concrete job list to the band-frame formatter. -/
noncomputable section
namespace ScaleBandPlanCm

open BitTape BitXCode BitYCost
open TreeIO (tape width state)
open Stage3NumericMountCm (Query)
open ScaleBandJobCm (Spec)
open BitYProbeCount (packList)
open private expression selection from RunBandPlanCm

set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

@[expose] def specs (xs : List Spec) : T := BitYSparseMount.vec Spec.tree xs

@[expose] def coefficients (q : Query) (xs : List Spec) : T :=
  .pair (Stage3NumericMountCm.input q).right (specs xs)

@[expose] def input (q : Query) (xs : List Spec) : T := .pair (num q.N) (coefficients q xs)

@[expose] def jobs (q : Query) (xs : List Spec) := xs.map (ScaleBandJobCm.job q)

@[expose] def output (q : Query) (xs : List Spec) : T :=
  .pair (num q.N) (.pair (Stage3NumericMountCm.plan q) (RunBandPlanCm.jobs (jobs q xs)))

theorem selects (q : Query) (xs : List Spec) :
    RunBandPlanCm.follow [true, true] (output q xs) = RunBandPlanCm.jobs (jobs q xs) := by rfl

private theorem width_entry (xs : List Spec) (x : Spec) (h : x ∈ xs) :
    width x.tree ≤ width (specs xs) := by
  induction xs with
  | nil => simp at h
  | cons a tail ih =>
    change width x.tree ≤ width (.pair a.tree (specs tail))
    rw [TreeIO.pair_width]
    rcases List.mem_cons.mp h with same | later
    · rw [same]; omega
    · have small := ih later
      omega

private theorem job_code (q : Query) (xs : List Spec) :
    packList (xs.map (fun x => ScaleBandJobCm.result (q,x))) = RunBandPlanCm.jobs (jobs q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change T.pair (ScaleBandJobCm.result (q,x))
      (packList (xs.map fun y => ScaleBandJobCm.result (q,y))) =
      T.pair (ScaleBandJobCm.result (q,x)) (RunBandPlanCm.jobs (jobs q xs))
    rw [ih]

private def item := ScaleBandJobCm.body
private def mount := BitYSeed.body Stage3NumericMountCm.fast

@[expose] def itemBound (q : Query) (xs : List Spec) :=
  ScaleBandJobCm.budget (width (ScaleBandJobCm.geometry q) + width (specs xs) + 1)

@[expose] def scaleFee (q : Query) (xs : List Spec) :=
  (Stage3NumericMountCm.width q + 2) ^ BitYSeed.exp Stage3NumericMountCm.fast +
    xs.length * (itemBound q xs + 32) + 80

private def finish : T :=
  let geometry := T.mk T.arg.fst T.arg.snd.snd.fst
  let raw := T.outer.fst.snd.snd
  let mapped := T.app (.lam (BitYFlag.mapBody item)) (.mk geometry raw)
  .mk T.arg.fst (.mk .arg mapped)

private def scale : T :=
  .app (.lam finish) (.app (.lam mount) (.mk T.arg.fst T.arg.snd.fst))

def program : T := .pair (.mk scale (.literal (.bit false))) .nil

theorem counted (q : Query) (xs : List Spec) :
    Call program (input q xs) (.pair (output q xs) (.bit false)) (scaleFee q xs) := by
  apply Call.body
  let env := TreeIO.frame program.left (input q xs) .nil
  let inner := TreeIO.frame finish (Stage3NumericMountCm.plan q) env
  have source : Within .arg env (input q xs) 2 := Within.arg
  have made := Within.app Within.lam (source.left.mk source.right.left)
    (BitYSeed.priced Stage3NumericMountCm.fast q (.pair mount env))
  have old : Within T.outer.fst inner (input q xs) 4 := Within.outer.left
  have setup : Within .arg inner (Stage3NumericMountCm.plan q) 2 := Within.arg
  have geom : Within (T.mk T.arg.fst T.arg.snd.snd.fst) inner (ScaleBandJobCm.geometry q) 9 :=
    setup.left.mk setup.right.right.left
  have rep : RL (fun (a : Spec) t => t = a.tree) xs (specs xs) :=
    BitYSparseMount.represents Spec.tree xs (fun _ => rfl)
  have each : ∀ a ∈ xs, ∀ v, v = a.tree → ∀ ρ,
      Within item (.pair (.pair (ScaleBandJobCm.geometry q) v) ρ) (ScaleBandJobCm.result (q,a))
        (itemBound q xs) := by
    intro a found v same ρ
    subst v
    have le := width_entry xs a found
    have h := ScaleBandJobCm.counted q a ρ
    apply h.mono
    apply ScaleBandJobCm.budget_mono
    change width (T.pair (ScaleBandJobCm.geometry q) a.tree) ≤
      width (ScaleBandJobCm.geometry q) + width (specs xs) + 1
    rw [TreeIO.pair_width]
    omega
  have rows := BitYFlag.map_run (p := item) (fun a => ScaleBandJobCm.result (q,a)) xs rep
    (itemBound q xs) each inner
  rw [job_code q xs] at rows
  have built := Within.app Within.lam (geom.mk old.right.right) rows
  have closed := (Within.app Within.lam made (setup.left.mk (setup.mk built))).mk
    (Within.literal (y := .bit false))
  change Within program.left env (.pair (output q xs) (.bit false)) (scaleFee q xs)
  exact closed.mono (by unfold scaleFee; omega)

def fromPath (path : List Bool) : T :=
  .pair (.app (.literal program) (.mk T.arg.fst (expression path .arg))) .nil

@[expose] def pathFee (path : List Bool) (q : Query) (xs : List Spec) := scaleFee q xs + path.length + 12

theorem selected (path : List Bool) (q : Query) (raw : T) (xs : List Spec)
    (chosen : RunBandPlanCm.follow path (.pair (num q.N) raw) = coefficients q xs) :
    Call (fromPath path) (.pair (num q.N) raw) (.pair (output q xs) (.bit false)) (pathFee path q xs) := by
  apply Call.body
  let env := TreeIO.frame (fromPath path).left (.pair (num q.N) raw) .nil
  have a : Within .arg env (.pair (num q.N) raw) 2 := Within.arg
  have projected := selection path a
  rw [chosen] at projected
  exact ((counted q xs).run Within.literal (a.left.mk projected)).mono (by unfold pathFee; omega)

def block (path : List Bool) := TreeIO.body (fromPath path)

theorem physical (path : List Bool) (q : Query) (raw : T) (xs : List Spec)
    (chosen : RunBandPlanCm.follow path (.pair (num q.N) raw) = coefficients q xs) :
    (block path).Exec (state (.pair (num q.N) raw) true) (state (output q xs) false)
      (TreeIO.bill (fromPath path) (.pair (num q.N) raw) (output q xs) false (pathFee path q xs)) :=
  TreeIO.one (selected path q raw xs chosen)

end ScaleBandPlanCm

#print axioms ScaleBandPlanCm.counted
#print axioms ScaleBandPlanCm.physical
