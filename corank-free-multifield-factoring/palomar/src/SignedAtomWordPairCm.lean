/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedAtomFieldInputCm
public import SignedOccurrenceFieldMountCm
public import SignedWordPairRepeatCm

public section

/-! Compile one selected signed atom to the two actual coefficient
word streams. The count, point tree, and words are shared on tape. -/
noncomputable section
namespace SignedAtomWordPairCm

open BitTape BitTape.Order BitTape.Order.Stream
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)
open ExpandedSignedFieldPacketCm (numeratorWord denominatorWord)
open SignedAtomFieldInputCm (occurrence)
open SignedFieldOccurrenceExpandCm (tree)
open ExpandedRadixRecoveryCm (injection overlay overlay_at sub injection_off overlay_off)
open LiteralPublicOrder (Word)
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

abbrev Input := SignedAtomFieldInputCm.Tape
abbrev Field := SignedOccurrenceFieldMountCm.Tape
abbrev Repeat := SignedWordPairRepeatCm.Tape
abbrev Tape := Input ⊕ (Field ⊕ Repeat)

@[expose] def bank (i : Store Input Cell) (f : Store Field Cell) (r : Store Repeat Cell) : Store Tape Cell
  | .inl x => i x
  | .inr (.inl x) => f x
  | .inr (.inr x) => r x

@[expose] def treeAt : Field := .inl (.inl (.inl .x))
@[expose] def numeratorOut : Tape := .inr (.inr .numeratorOut)
@[expose] def denominatorOut : Tape := .inr (.inr .denominatorOut)

private def inputLink := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)

private def fieldPort (i : Field) : Tape :=
  if i = treeAt then .inl SignedAtomFieldInputCm.treeAt else .inr (.inl i)

private def fieldLink := injection fieldPort (by
  intro i j h
  by_cases a : i = treeAt <;> by_cases b : j = treeAt <;> simp_all [fieldPort])

private def repeatPort : Repeat → Tape
  | .count => .inl SignedAtomFieldInputCm.countAt
  | .numerator => .inr (.inl SignedOccurrenceFieldMountCm.numeratorAt)
  | .denominator => .inr (.inl SignedOccurrenceFieldMountCm.denominatorAt)
  | i => .inr (.inr i)

private def repeatLink := injection repeatPort (by
  intro i j h; cases i <;> cases j <;> first | rfl | cases h)

def block := ((inputLink.subcall SignedAtomFieldInputCm.block).seq
  (fieldLink.subcall SignedOccurrenceFieldMountCm.block)).seq
    (repeatLink.subcall SignedWordPairRepeatCm.block)

@[expose] def fieldStart {N : ℕ} (low : Word) (a : ℤ) (m : ZMod N) (p v : Word) : Store Field Cell :=
  SignedOccurrenceFieldMountCm.bank
    (SignedPointStreamCm.bank
      (SignedOccurrencePointCm.bank (Pair.setup [] [] [] []) [] []) [] [])
    (SignedFieldWordRouteCm.bank (Order.Field.running low a m [] p v) [] [] [])

@[expose] def initial {N : ℕ} (e : SignedAtom) (low : Word) (a : ℤ) (m : ZMod N) (p v : Word)
    (outNum outDen : List Cell) :=
  bank (SignedAtomFieldInputCm.bank (TreeIO.state (signedAtomTree e) true) [])
    (fieldStart low a m p v) (SignedWordPairRepeatCm.bank [] [] outNum outDen 0)

@[expose] def price (A : ℕ) (e : SignedAtom) (low : Word) (a : ℤ) :=
  let o := occurrence e
  SignedAtomFieldInputCm.price e + 1 +
    (SignedOccurrenceFieldMountCm.pointPrice o+1+SignedFieldWordRouteCm.price A low a o) + 1 +
    SignedWordPairRepeatCm.cost (word (numeratorWord a o)) (word (denominatorWord low a o)) e.2.natAbs

theorem exec {N : ℕ} (A : ℕ) (e : SignedAtom) (low : Word) (a : ℤ) (m : ZMod N)
    (p v : Word) (outNum outDen : List Cell) :
    let o := occurrence e
    let num := word (numeratorWord a o)
    let den := word (denominatorWord low a o)
    ∃ final, block.Exec (initial e low a m p v outNum outDen) final (price A e low a) ∧
      final numeratorOut = SignedWordPairRepeatCm.repeated num e.2.natAbs ++ outNum ∧
      final denominatorOut = SignedWordPairRepeatCm.repeated den e.2.natAbs ++ outDen := by
  intro o num den
  let before := initial e low a m p v outNum outDen
  let ready := SignedAtomFieldInputCm.bank (TreeIO.state (tree o) true) (Compact.bin e.2.natAbs)
  let decoded := overlay inputLink before ready
  have first := sub inputLink Sum.inl (fun _ => rfl) (m := before) (SignedAtomFieldInputCm.exec e) (fun _ => rfl)
  obtain ⟨paired, produced, top, bottom⟩ := SignedOccurrenceFieldMountCm.exec A low a m o [] p v
  have second := sub fieldLink fieldPort (fun _ => rfl) (m := decoded) produced (by
    intro i
    by_cases same : i = treeAt
    · subst i
      rw [fieldPort, ite_eq_left rfl]
      exact (overlay_at inputLink before ready (i := SignedAtomFieldInputCm.treeAt) rfl).symm
    · rw [fieldPort, ite_eq_right same]
      have absent : inputLink.fromSlot (.inr (.inl i)) = none :=
        injection_off _ _ (fun _ => Sum.inl_ne_inr)
      dsimp only [decoded]
      rw [overlay_off inputLink before ready absent]
      rcases i with (((j|j)|j)|j)
      · cases j <;> first | rfl | exact (same rfl).elim
      · cases j <;> rfl
      · cases j <;> rfl
      · rfl)
  let words := overlay fieldLink decoded paired
  have count : words (.inl SignedAtomFieldInputCm.countAt) = Compact.bin e.2.natAbs := by
    have unavailable : fieldLink.fromSlot (.inl SignedAtomFieldInputCm.countAt) = none := by
      apply injection_off
      intro j eq
      by_cases h : j = treeAt
      · rw [fieldPort, ite_eq_left h] at eq
        cases eq
      · rw [fieldPort, ite_eq_right h] at eq
        cases eq
    exact (overlay_off fieldLink decoded paired unavailable).trans
      (overlay_at inputLink before ready (i := SignedAtomFieldInputCm.countAt) rfl)
  have madeNum : words (.inr (.inl SignedOccurrenceFieldMountCm.numeratorAt)) = num :=
    (overlay_at fieldLink decoded paired (i := SignedOccurrenceFieldMountCm.numeratorAt)
      (by simp [fieldLink, injection, fieldPort, treeAt, SignedOccurrenceFieldMountCm.numeratorAt])).trans top
  have madeDen : words (.inr (.inl SignedOccurrenceFieldMountCm.denominatorAt)) = den :=
    (overlay_at fieldLink decoded paired (i := SignedOccurrenceFieldMountCm.denominatorAt)
      (by simp [fieldLink, injection, fieldPort, treeAt, SignedOccurrenceFieldMountCm.denominatorAt])).trans bottom
  have more (i : Repeat) : words (.inr (.inr i)) = before (.inr (.inr i)) := by
    have absent : fieldLink.fromSlot (.inr (.inr i)) = none := by
      apply injection_off
      intro j eq
      by_cases h : j = treeAt
      · rw [fieldPort, ite_eq_left h] at eq
        cases eq
      · rw [fieldPort, ite_eq_right h] at eq
        cases eq
    exact (overlay_off fieldLink decoded paired absent).trans
      (overlay_off inputLink before ready (injection_off _ _ (fun _ => by nofun)))
  have repeatRun := sub repeatLink repeatPort (fun _ => rfl) (m := words)
    (SignedWordPairRepeatCm.exec num den outNum outDen e.2.natAbs) (by
      intro i
      cases i with
      | count => exact count.symm
      | numerator => exact madeNum.symm
      | denominator => exact madeDen.symm
      | numeratorOut => exact (more .numeratorOut).symm
      | denominatorOut => exact (more .denominatorOut).symm
      | carry => exact (more .carry).symm
      | scratch => exact (more .scratch).symm)
  exact ⟨_, (first.seq second).seq repeatRun,
    overlay_at repeatLink _ _ (i := .numeratorOut) rfl,
    overlay_at repeatLink _ _ (i := .denominatorOut) rfl⟩

end SignedAtomWordPairCm

#print axioms SignedAtomWordPairCm.exec
