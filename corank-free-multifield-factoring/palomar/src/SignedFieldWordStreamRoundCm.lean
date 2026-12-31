/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldWordStreamCoreCm
public import Batteries.Tactic.OpenPrivate
import all SignedFieldWordStreamBaseCm

@[expose] public section

noncomputable section
namespace SignedFieldWordStreamCm

open BitTape BitTape.Packing BitTape.Order BitTape.Order.Stream BitTape.Order.Lift
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open ExpandedSignedFieldPacketCm (numerator denominatorWords)
open LiteralPublicOrder (Word)
open scoped Classical

set_option maxHeartbeats 250000
set_option maxRecDepth 3500

theorem round_exec {N : ℕ} (A : ℕ) (e : SignedAtom)
    (low : Word) (a : ℤ) (m : ZMod N) (p v : Word) (rest num den : List Cell) :
    let cfg := Field.running low a m [] p v
    let o := SignedAtomFieldInputCm.occurrence e
    atomLap.Exec (start cfg (frame e ++ rest) num den)
      (start cfg rest
        (SignedWordPairRepeatCm.repeated (word (ExpandedSignedFieldPacketCm.numeratorWord a o)) e.2.natAbs ++ num)
        (SignedWordPairRepeatCm.repeated (word (ExpandedSignedFieldPacketCm.denominatorWord low a o)) e.2.natAbs ++ den))
      (lapFee A cfg low a e) := by
  intro cfg o
  obtain ⟨out, ran, gotNum, gotDen⟩ := core_exec A e low a m p v rest num den
  let ticks := coreFee A cfg low a e
  have room (i : Tape) (off : keepCell i = false) : ((bank out cfg rest) i).length ≤ ticks := by
    have a := ran.length i
    have b := Nat.add_le_add_right (safe_clear cfg (frame e++rest) num den i off) ticks
    exact a.trans (by simpa only [Nat.zero_add] using b)
  have wiped := Sweep.exec keepCell (bank out cfg rest) ticks room
  have eq := (reset out cfg rest).trans (congrArg₂ (start cfg rest) gotNum gotDen)
  rw [eq] at wiped
  have whole := ran.seq wiped
  have clockEq : ticks+1+(ticks+1) = lapFee A cfg low a e := by
    change ticks+1+(ticks+1) = 2*ticks+2
    omega
  rw [clockEq] at whole
  exact whole

#print axioms round_exec

end SignedFieldWordStreamCm
