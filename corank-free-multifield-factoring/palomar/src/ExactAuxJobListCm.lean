/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExactAuxJobCodecCm
public import CofinalAuxInputCm
public import Batteries.Tactic.OpenPrivate
import all ScaleBandPlanCm
import all ExactAuxJobCodecCm

@[expose] public section

/-! Compile all narrow band jobs from the exact auxiliary geometry and
the descending rational plan on the reached numeric tape. -/
noncomputable section
namespace ExactAuxJobListCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYProbeCount (packList)
open TreeIO (width)
open Stage3NumericMountCm (Query)
open ScaleBandJobCm (Spec)
open private width_entry from ScaleBandPlanCm

set_option maxRecDepth 31000
set_option maxHeartbeats 4600000

def input (q : Query) (xs : List Spec) : T :=
  .pair (ExactAuxDegreeMountCm.packet q) (ScaleBandPlanCm.specs xs)

def jobs (q : Query) (xs : List Spec) := xs.map (ExactAuxJobCodecCm.job q)

def encoded (q : Query) (xs : List Spec) := RunBandPlanCm.jobs (jobs q xs)

def output (q : Query) (xs : List Spec) := T.pair (num q.N) (encoded q xs)

private theorem ordered (q : Query) (xs : List Spec) :
    packList (xs.map (fun a => ExactAuxJobCodecCm.output (q,a))) = encoded q xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change T.pair (ExactAuxJobCodecCm.output (q,a))
      (packList (tail.map (fun a => ExactAuxJobCodecCm.output (q,a)))) =
      T.pair (ExactAuxJobCodecCm.output (q,a)) (encoded q tail)
    rw [ih]

def item (q : Query) (xs : List Spec) :=
  ExactAuxJobCodecCm.charge (width (input q xs))

private theorem item_charge (q : Query) (xs : List Spec) (a : Spec) (h : a ∈ xs) :
    ExactAuxJobCodecCm.charge (ExactAuxJobCodecCm.room (q,a)) ≤ item q xs := by
  have small := width_entry xs a h
  unfold item ExactAuxJobCodecCm.charge ExactAuxJobCodecCm.room ExactAuxJobCodecCm.input input
  apply Nat.pow_le_pow_left
  simp only [TreeIO.pair_width]
  omega

def program : T :=
  .pair ((T.arg.fst.fst.mk (.app (.lam (BitYFlag.mapBody ExactAuxJobCodecCm.body)) T.arg)).mk
    (.literal (.bit false))) .nil

def visits (q : Query) (xs : List Spec) := xs.length * (item q xs + 32) + 20

theorem counted (q : Query) (xs : List Spec) :
    Call program (input q xs) (.pair (output q xs) (.bit false)) (visits q xs) := by
  apply Call.body
  let e := TreeIO.frame program.left (input q xs) .nil
  have a : Within .arg e (input q xs) 2 := Within.arg
  have rep : RL (fun (t : Spec) v => v = t.tree) xs (ScaleBandPlanCm.specs xs) :=
    BitYSparseMount.represents Spec.tree xs (fun _ => rfl)
  have around (t : Spec) (ht : t ∈ xs) (v : T) (agree : v = t.tree) (ρ : T) :
      Within ExactAuxJobCodecCm.body (.pair (.pair (ExactAuxDegreeMountCm.packet q) v) ρ)
        (ExactAuxJobCodecCm.output (q,t)) (item q xs) := by
    subst v
    exact (ExactAuxJobCodecCm.counted (q,t) ρ).mono (item_charge q xs t ht)
  have frames := BitYFlag.map_run (p := ExactAuxJobCodecCm.body)
    (fun t => ExactAuxJobCodecCm.output (q,t)) xs rep (item q xs) around e
  rw [ordered q xs] at frames
  exact ((a.left.left.mk (Within.app Within.lam a frames)).mk Within.literal).mono (by unfold visits; omega)

theorem reached (p : CofinalAuxInputCm.Plan) :
    (TreeIO.body program).Exec
      (TreeIO.state (CofinalAuxInputCm.output p).left true)
      (TreeIO.state (output p.numeric p.bands) false)
      (TreeIO.bill program (input p.numeric p.bands) (output p.numeric p.bands) false (visits p.numeric p.bands)) :=
  TreeIO.one (counted p.numeric p.bands)

end ExactAuxJobListCm

#print axioms ExactAuxJobListCm.reached
