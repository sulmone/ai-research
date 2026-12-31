/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSignedFieldPacketCm
public import SignedAtomMultiplicityCm

public section

/-! The actual field coefficient producer leaves the unscaled and
scaled words in two live slots. Route the unscaled word to the
denominator exactly when the reached occurrence has negative sign. -/
noncomputable section
namespace SignedFieldWordRouteCm

open BitTape BitTape.Order BitTape.Order.Stream BitTape.Order.Lift
open LiteralPublicOrder (Word initial)
open ExpandedSignedFieldPacketCm (Occurrence numeratorWord denominatorWord)
open MainInternalRequestLoop (Atom)
open BitPublicOrderClock (scale_value)

set_option maxHeartbeats 1100000
set_option maxRecDepth 29000

inductive Extra
  | sign | numerator | denominator
  deriving DecidableEq

instance : Fintype Extra := ⟨{.sign, .numerator, .denominator}, by intro i; cases i <;> simp⟩

abbrev Tape := Slot ⊕ Extra

def bank (s : Mem) (sign numerator denominator : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr .sign => sign
  | .inr .numerator => numerator
  | .inr .denominator => denominator

private def fieldLink : Link Slot Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (j|j) i h <;> cases h
    rfl

private def numerator := Block.copy (.inl 16 : Tape) (.inr .numerator) (by decide)

private def denominator (negative : Bool) :=
  Block.copy (.inl (if negative then 15 else 8) : Tape) (.inr .denominator) (by nofun)

private def negative (v : View Tape Cell) := v (.inr .sign) == some (.bit true)

def route := numerator.seq (Rational.Branch.choose negative (denominator true) (denominator false))

def block := (fieldLink.subcall Field.make).seq route

@[expose] def copyFee (v : List Cell) := 3*v.length+4

@[expose] def price (A : ℕ) (low : Word) (a : ℤ) (o : Occurrence) :=
  10*Field.item A a o.1.atom + 1 +
    (copyFee (word (numeratorWord a o)) + 1 + (copyFee (word (denominatorWord low a o)) + 2))

theorem exec {N : ℕ} (A : ℕ) (low : Word) (a : ℤ) (m : ZMod N)
    (o : Occurrence) (xs : List Atom) (p v : Word) :
    let before := Field.running low a m (o.1.atom::xs) p v
    let after := Field.made A a o.1.atom (Field.running low a m xs p v)
    block.Exec (bank before [.bit o.2] [] [])
      (bank after [.bit o.2] (word (numeratorWord a o)) (word (denominatorWord low a o)))
      (price A low a o) := by
  intro before after
  have made := fieldLink.subrun (Field.make_exec A low a m o.1.atom xs p v)
    (m := bank before [.bit o.2] [] []) (s := bank after [.bit o.2] [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|i) h; cases h; cases i <;> rfl)
  have values : after 16 = word (numeratorWord a o) := by
    change word (BitPublicOrderClock.scaleRun A a (LiteralPhysicalFieldData.atomWord a o.1.atom)).1 =
      word (numeratorWord a o)
    rw [scale_value]
    rfl
  have copied := Block.copy_exec (m := bank after [.bit o.2] [] [])
    (s := bank after [.bit o.2] (word (numeratorWord a o)) [])
    (.inl 16 : Tape) (.inr .numerator) (by decide) values rfl rfl (by
      rintro (_|i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim)
  have side : after (if o.2 then 15 else 8) = word (denominatorWord low a o) := by
    cases flag : o.2
    · simp only [flag, Bool.false_eq_true, ite_false, denominatorWord]
      rfl
    · simp only [flag, ite_true, denominatorWord]
      rfl
  have second := Block.copy_exec
    (m := bank after [.bit o.2] (word (numeratorWord a o)) [])
    (s := bank after [.bit o.2] (word (numeratorWord a o)) (word (denominatorWord low a o)))
    (.inl (if o.2 then 15 else 8) : Tape) (.inr .denominator) (by nofun) side rfl rfl (by
      rintro (_|i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim)
  have choose : (Rational.Branch.choose negative (denominator true) (denominator false)).Exec
      (bank after [.bit o.2] (word (numeratorWord a o)) [])
      (bank after [.bit o.2] (word (numeratorWord a o)) (word (denominatorWord low a o)))
      (copyFee (word (denominatorWord low a o)) + 2) := by
    cases flag : o.2
    · apply Rational.Branch.choose_no (cond := negative) rfl
      simpa [flag, denominator, copyFee] using second
    · apply Rational.Branch.choose_yes (cond := negative) rfl
      simpa [flag, denominator, copyFee] using second
  exact made.seq (copied.seq choose)

end SignedFieldWordRouteCm

#print axioms SignedFieldWordRouteCm.exec
