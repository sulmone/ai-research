/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldWordStreamBaseCm
public import Batteries.Tactic.OpenPrivate
import all SignedFieldWordStreamBaseCm
import all SignedAtomWordPairCm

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

theorem reset (work : Store Work Cell) (cfg : Mem) (rest : List Cell) :
    Sweep.retain keepCell (bank work cfg rest) =
      start cfg rest (work SignedAtomWordPairCm.numeratorOut) (work SignedAtomWordPairCm.denominatorOut) := by
  funext i
  rcases i with ((i|(f|r))|(c|u))
  · simp only [Sweep.retain, keepCell, bank, start, blankWork, SignedAtomWordPairCm.bank,
      Bool.false_eq_true, ite_false]
  · simp only [Sweep.retain, keepCell, bank, start, blankWork, SignedAtomWordPairCm.bank,
      Bool.false_eq_true, ite_false]
  · cases r <;> simp only [Sweep.retain, keepCell, bank, start, blankWork, SignedAtomWordPairCm.bank,
      SignedWordPairRepeatCm.bank, SignedAtomWordPairCm.numeratorOut, SignedAtomWordPairCm.denominatorOut,
      Bool.false_eq_true, ite_false, ite_true]; rfl
  · simp only [Sweep.retain, keepCell, bank, start, ite_true]
  · simp only [Sweep.retain, keepCell, bank, start, ite_true]

theorem safe_clear (cfg : Mem) (frames num den : List Cell) :
    ∀ i, keepCell i = false → ((start cfg frames num den) i).length ≤ 0 := by
  rintro ((i|(f|r))|(c|u)) h
  · rfl
  · rfl
  · cases r <;> first | rfl | cases h
  · cases h
  · cases h

theorem core_exec {N : ℕ} (A : ℕ) (e : SignedAtom)
    (low : Word) (a : ℤ) (m : ZMod N) (p v : Word) (rest num den : List Cell) :
    let cfg := Field.running low a m [] p v
    let o := SignedAtomFieldInputCm.occurrence e
    ∃ out : Store Work Cell, atomCore.Exec (start cfg (frame e ++ rest) num den)
      (bank out cfg rest) (coreFee A cfg low a e) ∧
      out SignedAtomWordPairCm.numeratorOut =
        SignedWordPairRepeatCm.repeated (word (ExpandedSignedFieldPacketCm.numeratorWord a o)) e.2.natAbs ++ num ∧
      out SignedAtomWordPairCm.denominatorOut =
        SignedWordPairRepeatCm.repeated (word (ExpandedSignedFieldPacketCm.denominatorWord low a o)) e.2.natAbs ++ den := by
  intro cfg o
  have read := frame_exec e cfg rest num den
  have armed := arm (TreeIO.tape (signedAtomTree e)) cfg rest num den
  have configured := install e low a m p v rest num den
  obtain ⟨out, computed, outNum, outDen⟩ := SignedAtomWordPairCm.exec A e low a m p v num den
  have run := atomLink.subrun computed
    (m := bank (SignedAtomWordPairCm.initial e low a m p v num den) cfg rest)
    (s := bank out cfg rest)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|i) h
      · have hit := atomLink.forward i (.inl i) rfl
        rw [hit] at h
        cases h
      · cases i <;> rfl)
  exact ⟨out, ((read.seq armed).seq configured).seq run, outNum, outDen⟩

end SignedFieldWordStreamCm
