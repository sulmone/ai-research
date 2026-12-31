/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRowChronologyCm
public import BitTapeCountdown
public import BitTapeMove
public import Batteries.Tactic.OpenPrivate
import all PrivateRowChronologyCm
import all BitTapeCountdown
import all BitTapeMove

public section

/-! Repeat both reached coefficient words with one physical binary
counter, keeping the signed denominator paired with its numerator. -/
noncomputable section
namespace SignedWordPairRepeatCm

open BitTape
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxHeartbeats 1300000
set_option maxRecDepth 29000

inductive Tape where
  | numerator | denominator | numeratorOut | denominatorOut | scratch | count | carry
  deriving DecidableEq

@[expose] instance : Fintype Tape := ⟨{.numerator, .denominator, .numeratorOut, .denominatorOut,
  .scratch, .count, .carry}, by intro i; cases i <;> simp⟩

@[expose] def bank (num den outNum outDen : List Cell) (n : ℕ) (tmp : List Cell := []) : Store Tape Cell
  | .numerator => num
  | .denominator => den
  | .numeratorOut => outNum
  | .denominatorOut => outDen
  | .scratch => tmp
  | .count => Compact.bin n
  | .carry => []

private def source (neg : Bool) : Tape := if neg then .denominator else .numerator
private def sink (neg : Bool) : Tape := if neg then .denominatorOut else .numeratorOut

private def turnLink (neg : Bool) : Link Bool Tape where
  toSlot | false => some .scratch | true => some (sink neg)
  fromSlot
    | .scratch => some false
    | .numeratorOut => if neg then none else some true
    | .denominatorOut => if neg then some true else none
    | _ => none
  forward := by intro i j h; cases i <;> cases neg <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases neg <;> cases h <;> rfl

private def countLink : Link Bool Tape where
  toSlot | false => some .count | true => some .carry
  fromSlot | .count => some false | .carry => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def append (neg : Bool) :=
  (Block.copy (source neg) .scratch (by cases neg <;> decide)).seq
    ((turnLink neg).subcall (transfer (some .sep)))

private def decrement := countLink.call Countdown.rule (.scan false) .done Countdown.stopped
private def lap := ((append false).seq (append true)).seq decrement
def block := lap.loop .count

@[expose] def item (w : List Cell) := .sep :: w.reverse

@[expose] def appendFee (w : List Cell) := 3*w.length+4+1+(w.length+1)

private theorem append_exec (neg : Bool) (num den outNum outDen : List Cell) (n : ℕ) :
    let w := if neg then den else num
    (append neg).Exec (bank num den outNum outDen n)
      (bank num den (if neg then outNum else item num ++ outNum)
        (if neg then item den ++ outDen else outDen) n) (appendFee w) := by
  intro w
  have copied := Block.copy_exec (source neg) .scratch (by cases neg <;> decide)
    (m := bank num den outNum outDen n) (s := bank num den outNum outDen n w)
    (by cases neg <;> rfl) rfl rfl (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have moved := (turnLink neg).subrun (transferExec (some .sep) w (if neg then outDen else outNum))
    (m := bank num den outNum outDen n w)
    (s := bank num den (if neg then outNum else item num ++ outNum)
      (if neg then item den ++ outDen else outDen) n)
    (by intro b; cases b <;> cases neg <;> rfl)
    (by intro b; cases b <;> cases neg <;> rfl)
    (by intro i h; cases i <;> cases neg <;> first | rfl | cases h)
  exact copied.seq moved

private theorem decremented (num den outNum outDen : List Cell) (n : ℕ) :
    decrement.Exec (bank num den outNum outDen (n+1)) (bank num den outNum outDen n)
      (2*Countdown.borrow (Countdown.code (n+1))+3) := by
  apply countLink.invoke Countdown.stopped (Countdown.down n)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> first | rfl | cases h

@[expose] def lapFee (num den : List Cell) (n : ℕ) :=
  appendFee num + 1 + appendFee den + 1 + (2*Countdown.borrow (Countdown.code n)+3)

@[expose] def cost (num den : List Cell) : ℕ → ℕ
  | 0 => 1
  | n+1 => lapFee num den (n+1) + 2 + cost num den n

@[expose] def repeated (w : List Cell) (n : ℕ) := (List.replicate n (item w)).flatten

theorem exec (num den outNum outDen : List Cell) (n : ℕ) :
    block.Exec (bank num den outNum outDen n)
      (bank num den (repeated num n ++ outNum) (repeated den n ++ outDen) 0)
      (cost num den n) := by
  induction n generalizing outNum outDen with
  | zero => exact Block.exit lap (i := .count) rfl
  | succ n ih =>
    have first := append_exec false num den outNum outDen (n+1)
    have second := append_exec true num den (item num ++ outNum) outDen (n+1)
    have down := decremented num den (item num ++ outNum) (item den ++ outDen) n
    have step : lap.Exec (bank num den outNum outDen (n+1))
        (bank num den (item num ++ outNum) (item den ++ outDen) n) (lapFee num den (n+1)) :=
      (first.seq second).seq down
    have positive : bank num den outNum outDen (n+1) [] .count ≠ [] := by
      change BitTape.bits (Countdown.code (n+1)) ≠ []
      have length : (BitTape.bits (Countdown.code (n+1))).length = (n+1).size := by
        simp [BitTape.bits]
      intro empty
      rw [empty, List.length_nil] at length
      exact (Nat.ne_of_gt (Nat.size_pos.mpr (Nat.succ_pos n))) length.symm
    have done := Block.Exec.iter (i := .count) step positive (ih (item num ++ outNum) (item den ++ outDen))
    have last (w : List Cell) : repeated w (n+1) = repeated w n ++ item w := by
      simp only [repeated, List.replicate_add, List.flatten_append, List.replicate_one,
        List.flatten_cons, List.flatten_nil, List.append_nil]
    simpa only [block, cost, last, List.append_assoc] using done

end SignedWordPairRepeatCm

#print axioms SignedWordPairRepeatCm.exec
