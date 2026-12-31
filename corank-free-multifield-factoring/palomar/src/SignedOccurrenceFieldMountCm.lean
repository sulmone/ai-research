/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedPointStreamCm
public import Batteries.Tactic.OpenPrivate
import all SignedFieldWordRouteCm
import all SignedPointStreamCm

public section

/-! Alias the reached sign and point stream directly into the
ordered field word producer for one expanded occurrence. -/
noncomputable section
namespace SignedOccurrenceFieldMountCm

open BitTape BitTape.Order BitTape.Order.Stream
open ExpandedRadixRecoveryCm (injection sub overlay overlay_at)
open ExpandedSignedFieldPacketCm (Occurrence numeratorWord denominatorWord)
open SignedFieldOccurrenceExpandCm (tree)
open MainInternalRequestLoop (Atom)
open LiteralPublicOrder (Word)
open scoped Classical
open SignedPointStreamCm (saved)

set_option maxHeartbeats 1300000
set_option maxRecDepth 29000

abbrev Point := SignedPointStreamCm.Tape
abbrev Field := SignedFieldWordRouteCm.Tape
abbrev Tape := Point ⊕ Field

@[expose] def bank (p : Store Point Cell) (f : Store Field Cell) : Store Tape Cell := Sum.elim p f

private def pointLink := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)

private def fieldPort (i : Field) : Tape :=
  if i = .inl 7 then .inl SignedPointStreamCm.pointsSlot else
    if i = .inr .sign then .inl SignedPointStreamCm.signSlot else .inr i

private def fieldLink := injection fieldPort (by
  intro i j eq
  by_cases p : i = .inl 7 <;> by_cases q : j = .inl 7 <;>
    by_cases s : i = .inr .sign <;> by_cases t : j = .inr .sign <;>
    simp_all [fieldPort, SignedPointStreamCm.pointsSlot, SignedPointStreamCm.signSlot])

@[expose] def numeratorAt : Tape := .inr (.inr .numerator)
@[expose] def denominatorAt : Tape := .inr (.inr .denominator)

def block := (pointLink.subcall SignedPointStreamCm.block).seq
  (fieldLink.subcall SignedFieldWordRouteCm.block)

@[expose] def pointPrice (o : Occurrence) :=
  SignedOccurrencePointCm.pointFee o+1+SignedOccurrencePointCm.signFee o+1+1+1+
    SignedPointStreamCm.measured o.1.atom.point.1 o.1.atom.point.2

theorem exec {N : ℕ} (A : ℕ) (low : Word) (a : ℤ) (m : ZMod N)
    (o : Occurrence) (tail : List Atom) (p v : Word) :
    let source := SignedPointStreamCm.bank
      (SignedOccurrencePointCm.bank (Pair.setup (TreeIO.tape (tree o)) [] [] []) [] [])
      [] (Order.Field.points tail)
    let scratch := SignedFieldWordRouteCm.bank (Order.Field.running low a m [] p v) [] [] []
    ∃ final, block.Exec (bank source scratch) final
      (pointPrice o+1+SignedFieldWordRouteCm.price A low a o) ∧
      final numeratorAt = word (numeratorWord a o) ∧
      final denominatorAt = word (denominatorWord low a o) := by
  intro source scratch
  obtain ⟨packed, sign, points⟩ := SignedPointStreamCm.produce o tail
  have first := sub pointLink Sum.inl (fun _ => rfl) (m := bank source scratch) packed (fun _ => rfl)
  have offered := SignedFieldWordRouteCm.exec A low a m o tail p v
  let reachedPoints := SignedPointStreamCm.bank (saved o [] []) [] (Order.Field.points (o.1.atom::tail))
  have aligned : ∀ i, SignedFieldWordRouteCm.bank (Order.Field.running low a m (o.1.atom::tail) p v)
      [.bit o.2] [] [] i = (overlay pointLink (bank source scratch) reachedPoints) (fieldPort i) := by
    intro i
    by_cases atPoint : i = .inl 7
    · subst i
      rw [fieldPort, ite_eq_left rfl, overlay_at pointLink _ _ (i := SignedPointStreamCm.pointsSlot) rfl]
      exact points.symm
    · by_cases atSign : i = .inr .sign
      · subst i
        rw [fieldPort, ite_eq_right (by nofun), ite_eq_left rfl,
          overlay_at pointLink _ _ (i := SignedPointStreamCm.signSlot) rfl]
        exact sign.symm
      · rw [fieldPort, ite_eq_right atPoint, ite_eq_right atSign]
        have absent : pointLink.fromSlot (.inr i) = none :=
          ExpandedRadixRecoveryCm.injection_off _ _ (fun _ => by nofun)
        rw [ExpandedRadixRecoveryCm.overlay_off _ _ _ absent]
        rcases i with (j|k)
        · change Order.Field.running low a m (o.1.atom::tail) p v j = Order.Field.running low a m [] p v j
          have off : j ≠ 7 := fun h => atPoint (congrArg Sum.inl h)
          simp [Order.Field.running, Order.Field.input, Order.Lift.put, off]
        · cases k <;> first | rfl | exact (atSign rfl).elim
  have ran := sub fieldLink fieldPort (fun _ => rfl) offered aligned
  refine ⟨_, first.seq ran, ?_, ?_⟩
  · exact overlay_at fieldLink _ _ (i := .inr .numerator) (by simp [fieldLink, injection, fieldPort, numeratorAt])
  · exact overlay_at fieldLink _ _ (i := .inr .denominator) (by simp [fieldLink, injection, fieldPort, denominatorAt])

end SignedOccurrenceFieldMountCm

#print axioms SignedOccurrenceFieldMountCm.exec
