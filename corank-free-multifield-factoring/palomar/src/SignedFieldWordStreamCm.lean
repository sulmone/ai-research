/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldWordStreamRoundCm
public import Batteries.Tactic.OpenPrivate
import all SignedFieldWordStreamBaseCm
import all FieldConfigReplayCm

@[expose] public section

noncomputable section
namespace SignedFieldWordStreamCm

open BitTape BitTape.Packing BitTape.Order BitTape.Order.Stream BitTape.Order.Lift
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open ExpandedSignedFieldPacketCm (numerator denominatorWords)
open LiteralPublicOrder (Word)
open scoped Classical

set_option maxHeartbeats 1700000
set_option maxRecDepth 29000

private theorem reverse_words (w : Word) (n : ℕ) :
    (words (List.replicate n w)).reverse = SignedWordPairRepeatCm.repeated (word w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have add (c : List Cell) :
        SignedWordPairRepeatCm.repeated c (n+1) =
          SignedWordPairRepeatCm.repeated c n ++ SignedWordPairRepeatCm.item c := by
      simp only [SignedWordPairRepeatCm.repeated, List.replicate_add, List.flatten_append,
        List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [List.replicate_succ, words, List.flatMap_cons, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append] at ih ⊢
    rw [ih, add]
    rfl

def price (A : ℕ) (cfg : Mem) (low : Word) (a : ℤ) (es : List SignedAtom) :=
  (es.map (fun e => lapFee A cfg low a e+2)).sum+1

theorem exec {N : ℕ} (A : ℕ) (low : Word) (a : ℤ) (m : ZMod N) (p v : Word)
    (es : List SignedAtom) (num den : List Cell) :
    let cfg := Field.running low a m [] p v
    block.Exec (start cfg (input es) num den)
      (start cfg [] ((words (numerator a es)).reverse ++ num)
        ((words (denominatorWords low a es)).reverse ++ den)) (price A cfg low a es) := by
  intro cfg
  induction es generalizing num den with
  | nil => exact Block.exit atomLap (i := framesAt) rfl
  | cons e es ih =>
    let o := SignedAtomFieldInputCm.occurrence e
    let nq := ExpandedSignedFieldPacketCm.numeratorWord a o
    let dq := ExpandedSignedFieldPacketCm.denominatorWord low a o
    have step := round_exec A e low a m p v (input es) num den
    have occupied : start cfg (frame e ++ input es) num den framesAt ≠ [] := by
      change frame e ++ input es ≠ []
      simp [frame, Packing.segment, List.append_assoc]
    have later := ih (SignedWordPairRepeatCm.repeated (word nq) e.2.natAbs++num)
      (SignedWordPairRepeatCm.repeated (word dq) e.2.natAbs++den)
    have done := Block.Exec.iter (i := framesAt) step occupied later
    have reverseExpanded (q : Word) (n : ℕ) :
        (List.flatMap (fun q => word q ++ [Cell.sep]) (List.replicate n q)).reverse =
          SignedWordPairRepeatCm.repeated (word q) n := reverse_words q n
    simpa only [block, price, input, frame, Packing.batch, List.flatMap_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc, numerator, denominatorWords, ExpandedSignedFieldPacketCm.occurrences,
      ExpandedSignedFieldPacketCm.copies, List.map_append, List.map_replicate, words,
      List.flatMap_append, List.reverse_append, reverseExpanded, List.append_assoc,
      SignedAtomFieldInputCm.occurrence, nq, dq, o] using done

end SignedFieldWordStreamCm

#print axioms SignedFieldWordStreamCm.exec
