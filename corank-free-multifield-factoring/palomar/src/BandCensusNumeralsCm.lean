/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateCm
public import RetimedMainFloorRateCm

public section

/-! Compute the exact padded census size from the mounted strip.
Ordinary reports at fixed smoothness alphabets cost subexponential work. -/
noncomputable section
namespace BandCensusNumeralsCm

open BitTape BitXCode BitYCost BitYFeasible
open BitPrivateBudgetedRank (Strip)
open BitYPublic.Floor.Strip (tree size)
open BitYSource.Rank (width width_num width_small)
open Filter Real IntegerInputScales
open AuxiliaryPrintedScales (alphabet bits alphabetScale)
open RetimedMainFloorRateCm (Rate0 genus_rate)
open FifthHighBoxes (E)
open LateInternalGatePrices (genus)

set_option maxRecDepth 28000
set_option maxHeartbeats 5100000

@[expose] def count (s : Strip) := 2^width s

theorem fast : Num tree size count :=
  (Num.const 2).pow width_num width_small

@[expose] def program : T := .pair (.mk (BitYSeed.body fast.fast) (.literal (.bit true))) .nil

@[expose] def price (s : Strip) :=
  TreeIO.bill program (tree s) (num (count s)) true ((size s+2)^BitYSeed.exp fast.fast+2)

theorem counted (s : Strip) : Call program (tree s) (.pair (num (count s)) (.bit true))
    ((size s+2)^BitYSeed.exp fast.fast+2) :=
  Call.body ((BitYSeed.priced fast.fast s _).mk Within.literal)

theorem reached (s : Strip) : (TreeIO.body program).Exec
    (TreeIO.state (tree s) true) (TreeIO.state (num (count s)) true) (price s) :=
  TreeIO.one (counted s)

theorem rank_fit (s : Strip) (i : ℕ) (within : i < count s) : i.size≤width s :=
  Nat.size_le.mpr within

theorem ordinary_rate {d a : ℝ} (degree : 0<d) (smooth : 0<a) :
    Rate0 (fun N => genus (alphabet d a N)) := by
  apply genus_rate (l:=a)
  exact (alphabetScale d a degree smooth).congr (fun N => by
    simp [alphabet, E, log_pow])

end BandCensusNumeralsCm

#print axioms BandCensusNumeralsCm.reached
#print axioms BandCensusNumeralsCm.ordinary_rate
