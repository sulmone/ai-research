/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalParentFareCm
public import Batteries.Tactic.OpenPrivate
public import NarrowCarrierRankWalkCm
import all NarrowCarrierRankWalkCm
public import NarrowUniformCarrierRateCm
import all NarrowUniformCarrierRateCm

public section

/-! Bound the exact physical rank wrapper, independent of the decision
and actual fair tail. Its receipt returns only the rank, header, and
retained rational report. -/
noncomputable section
namespace NarrowRationalLapEnvelopeCm

open BitTape BitXCode BitYBackend Filter
open TreeIO (width)
open NarrowCarrierRankWalkCm (header packet kept reply remaining visits openRank closeRank lapBound)
open BitTape.Trial (drawn)
open BitYSource.Rank (Request)
open private extract restart from NarrowCarrierRankWalkCm
open private suspend_rate from NarrowUniformCarrierRateCm

set_option autoImplicit false
set_option maxRecDepth 33500
set_option maxHeartbeats 5750000

@[expose] def scanned (request : T) (i fuel slots work : ℕ) (ans : Option (T×T)) :=
  Suspend.roundFee openRank closeRank (header request i (fuel+1) slots)
    (.pair (num i) request) (reply ans) (packet request i fuel slots ans) true true 24 (visits i fuel slots) work

@[expose] def area (L C A : ℕ) := 300*(L+C+A+1)

def ceiling (L C A : ℕ) :=
  let U := area L C A
  Suspend.price openRank closeRank U+TreeIO.cubic extract (80*U+60)+TreeIO.cubic restart (80*U+60)+5*U+20

theorem bits_after {i f c C : ℕ} {ans : Option (T×T)}
    (ordinal : i.size ≤ C) (lane : (f+1).size ≤ C) (slots : c.size ≤ C) :
    (i+1).size ≤ C+2 ∧ f.size ≤ C ∧ (remaining ans c).size ≤ C := by
  have next := BitYArithmetic.size_add i 1
  have one : (1:ℕ).size=1 := by decide
  refine ⟨by omega,(Nat.size_le_size (Nat.le_succ f)).trans lane,?_⟩
  unfold remaining
  split
  · exact (Nat.size_le_size (Nat.sub_le _ _)).trans slots
  · exact slots

private theorem entry_width {i c C A : ℕ} {ans : Option (T×T)} (iRoom : i.size ≤ C)
    (line : width (reply ans) ≤ A) :
    width ((kept i ans c).getD .nil)≤4*C+A+3 := by
  have iWidth := Genus.width_num i
  by_cases empty : c=0
  · simp only [kept,empty,ite_true,Option.getD_none,TreeIO.nil_width]
    omega
  · cases ans with
    | none => simp only [kept,empty,ite_false,Option.map_none,Option.getD_none,TreeIO.nil_width]; omega
    | some row =>
      rcases row with ⟨x,y⟩
      simp only [kept,empty,ite_false,Option.map_some,Option.getD_some,TreeIO.pair_width]
      change width (.pair x y) ≤ A at line
      rw [TreeIO.pair_width] at line
      omega

theorem fee {request : T} {i f c L C A work : ℕ} {ans : Option (T×T)}
    (fits : width request ≤ L) (index : i.size ≤ C) (fuel : (f+1).size ≤ C) (slots : c.size ≤ C)
    (line : width (reply ans) ≤ A) :
    lapBound request i f c (scanned request i f c work ans) ans ≤ ceiling L C A+work := by
  let U := area L C A
  obtain ⟨index',fuel',slots'⟩ := bits_after (ans:=ans) index fuel slots
  have iw := Genus.width_num i
  have fw := Genus.width_num (f+1)
  have cw := Genus.width_num c
  have nw := Genus.width_num (i+1)
  have dw := Genus.width_num f
  have sw := Genus.width_num (remaining ans c)
  have retained := entry_width (c:=c) index line
  have head : width (header request i (f+1) c) ≤ U := by
    unfold header U area
    simp only [TreeIO.pair_width]
    omega
  have draw : width (.pair (num i) request) ≤ U := by
    rw [TreeIO.pair_width]
    unfold U area
    omega
  have answerWidth : width (reply ans) ≤ U := line.trans (by unfold U area; omega)
  have tail : width (header request (i+1) f (remaining ans c)) ≤ L+12*C+14 := by
    unfold header
    simp only [TreeIO.pair_width]
    omega
  have tailWidth := tail.trans (show L+12*C+14 ≤ U by unfold U area; omega)
  have rowWidth : width ((kept i ans c).getD .nil) ≤ U := retained.trans (by unfold U area; omega)
  have packetWidth : width (packet request i f c ans) ≤ U := by
    unfold packet U area
    rw [TreeIO.pair_width]
    omega
  have step : visits i f c ≤ U := by unfold visits U area; omega
  have rank : scanned request i f c work ans+1 ≤ Suspend.price openRank closeRank U+work :=
    Suspend.fits openRank closeRank true true work head draw answerWidth packetWidth
      (show 24 ≤ U by unfold U area; omega) step
  have select : TreeIO.bill extract (packet request i f c ans) ((kept i ans c).getD .nil)
      (kept i ans c).isSome 20 ≤ TreeIO.cubic extract (80*U+60) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    omega
  have resume : TreeIO.bill restart (packet request i f c ans) (header request (i+1) f (remaining ans c))
      (f != 0) 20 ≤ TreeIO.cubic restart (80*U+60) := by
    apply TreeIO.cubic_bound
    unfold TreeIO.visits
    omega
  unfold lapBound ceiling
  change _ ≤ Suspend.price openRank closeRank U+TreeIO.cubic extract (80*U+60)+TreeIO.cubic restart (80*U+60)+5*U+20+work
  omega

theorem rate {X : ℕ → Type} {L C A : Cost X} (l : Rate 0 L) (c : Rate 0 C) (a : Rate 0 A) :
    Rate 0 (fun N x=>ceiling (L N x) (C N x) (A N x)) := by
  let constant := Rate.c (X:=X)
  have wire : Rate 0 (fun N x=>area (L N x) (C N x) (A N x)) :=
    (constant 300).left (((l.add c).add a).add (constant 1))
  have gas := ((constant 80).left wire).add (constant 60)
  have cut := TreeIO.cubic_rate extract gas
  have back := TreeIO.cubic_rate restart gas
  have wrap := suspend_rate openRank closeRank wire
  rw [show (0:ℝ)+(0+0)=0 by norm_num] at cut back
  exact ((((wrap.add cut).add back).add ((constant 5).left wire)).add (constant 20))

end NarrowRationalLapEnvelopeCm

#print axioms NarrowRationalLapEnvelopeCm.fee
#print axioms NarrowRationalLapEnvelopeCm.rate
