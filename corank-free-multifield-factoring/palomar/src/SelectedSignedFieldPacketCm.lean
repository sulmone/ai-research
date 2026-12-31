/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SelectedExpandedSignedRowsCm
public import SignedFieldWordStreamCm
public import SignedFieldPacketWriterCm

public section

/-! A field job takes the exact reached signed rows and validated
reply, builds both coefficient streams, and writes its packet. -/
noncomputable section
namespace SelectedSignedFieldPacketCm

open BitTape BitTape.Order BitTape.Order.Stream
open LiteralPublicOrder (Word initial initial_length scale)
open LiteralPhysicalFieldData (product atomWord)
open SelectedExpandedFieldCm (SignedRow selected)
open ExpandedSignedFieldPacketCm (numerator denominatorWords)
open ExpandedRadixRecoveryCm (injection overlay overlay_at overlay_off injection_off sub)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

structure Recipe (N : ℕ) where
  field : ℕ
  modulus : Word
  ownLeading : ℤ
  root : ZMod N
  positive : 0 < modulus.length

@[expose] def Recipe.packet {N : ℕ} (r : Recipe N) (rows : List SignedRow) (reply : Pick.Answer) :
    MultiFieldFoldCm.Packet N where
  modulus := r.modulus
  factors := numerator r.ownLeading (selected rows r.field reply)
  denominator := product r.modulus (denominatorWords r.modulus r.ownLeading (selected rows r.field reply))
  root := r.root
  positive := r.positive
  nonempty := by
    intro q mem
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp mem
    simp [ExpandedSignedFieldPacketCm.numeratorWord, LiteralPublicOrder.scale, atomWord]

@[expose] def Recipe.link {N : ℕ} (r : Recipe N) (rows : List SignedRow) (reply : Pick.Answer)
    (m : ZMod N) (leadingUnit : (ZMod N)ˣ)
    (leading_eq : (leadingUnit : ZMod N) = (r.ownLeading : ZMod N))
    (root_eq : r.root = (r.ownLeading : ZMod N) * m) :
    ExpandedSignedFieldPacketCm.Link (r.packet rows reply) m (selected rows r.field reply) :=
  ⟨r.ownLeading, leadingUnit, leading_eq, root_eq, rfl, rfl⟩

theorem Recipe.denNonempty {N : ℕ} (r : Recipe N) (rows : List SignedRow) (reply : Pick.Answer) :
    ∀ q ∈ denominatorWords r.modulus r.ownLeading (selected rows r.field reply), q ≠ [] := by
  intro q mem
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp mem
  cases flag : o.2
  · simp only [ExpandedSignedFieldPacketCm.denominatorWord, flag, Bool.false_eq_true, ite_false]
    exact Field.not_nil r.positive (initial_length _ _)
  · simp [ExpandedSignedFieldPacketCm.denominatorWord, flag, atomWord]

abbrev Select := SelectedExpandedSignedRowsCm.Tape
abbrev Words := SignedFieldWordStreamCm.Tape
abbrev Writer := SignedFieldPacketWriterCm.Tape
abbrev Tape := Select ⊕ (Words ⊕ Writer)

@[expose] def bank (s : Store Select Cell) (w : Store Words Cell) (p : Store Writer Cell) : Store Tape Cell
  | .inl i => s i
  | .inr (.inl i) => w i
  | .inr (.inr i) => p i

@[expose] def packetAt : Tape := .inr (.inr (.inr .packet))

private def selectLink := injection (J := Tape) Sum.inl (fun _ _ => Sum.inl.inj)

private def wordPort (i : Words) : Tape :=
  if i = SignedFieldWordStreamCm.framesAt then .inl (.inr ()) else .inr (.inl i)

private def wordLink := injection wordPort (by
  intro i j h
  by_cases a : i = SignedFieldWordStreamCm.framesAt <;>
    by_cases b : j = SignedFieldWordStreamCm.framesAt <;> simp_all [wordPort])

private def writerPort : Writer → Tape
  | .inr .numerator => .inr (.inl SignedFieldWordStreamCm.numeratorOut)
  | .inr .denominator => .inr (.inl SignedFieldWordStreamCm.denominatorOut)
  | i => .inr (.inr i)

private def writerLink := injection writerPort (by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> first | rfl | cases h)

def block := ((selectLink.subcall SelectedExpandedSignedRowsCm.block).seq
  (wordLink.subcall SignedFieldWordStreamCm.block)).seq (writerLink.subcall SignedFieldPacketWriterCm.block)

@[expose] def Recipe.config {N : ℕ} (r : Recipe N) :=
  let one := initial r.modulus.length 1
  Field.running r.modulus r.ownLeading r.root [] one one

@[expose] def start {N : ℕ} (r : Recipe N) (rows : List SignedRow) (w : ℕ) (reply : Pick.Answer) (tail : List Cell) :=
  let p := r.packet rows reply
  let before := SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w
    (SelectedExpandedSignedRowsCm.view rows r.field) reply) (fun _ => [])
  bank before (SignedFieldWordStreamCm.start r.config [] [] [])
    (SignedFieldPacketWriterCm.bank (Add.bank (word p.initial) [] (word r.modulus)) [] [] []
      (SignedFieldPacketWriterCm.stem p).reverse (.mark::tail))

@[expose] def price {N : ℕ} (r : Recipe N) (rows : List SignedRow) (A w : ℕ) (reply : Pick.Answer) :=
  let atoms := selected rows r.field reply
  SelectedExpandedSignedRowsCm.measured w rows r.field reply + 1 +
    SignedFieldWordStreamCm.price A r.config r.modulus r.ownLeading atoms + 1 +
    SignedFieldPacketWriterCm.price A (r.packet rows reply) (denominatorWords r.modulus r.ownLeading atoms)

theorem exec {N : ℕ} (r : Recipe N) (rows : List SignedRow) (A w : ℕ)
    (reply : Pick.Answer) (tail : List Cell) :
    ∃ final, block.Exec (start r rows w reply tail) final (price r rows A w reply) ∧
      final packetAt = (r.packet rows reply).entry ++ tail := by
  let s := start r rows w reply tail
  let p := r.packet rows reply
  let cfg := r.config
  let atoms := selected rows r.field reply
  let num := (words p.factors).reverse
  let den := (words (denominatorWords r.modulus r.ownLeading atoms)).reverse
  let chosenStore : Store Select Cell := SelectedRationalRootsCm.bank
    (SelectedRationalRootsCm.drained
      (LedgerSelectedRowsCm.output (SelectedExpandedSignedRowsCm.view rows r.field) reply))
    (fun _ => SelectedExpandedSignedRowsCm.stream atoms)
  let read := overlay selectLink s chosenStore
  have chosen := sub selectLink Sum.inl (fun _ => rfl) (m := s)
    (SelectedExpandedSignedRowsCm.exec w rows r.field reply) (fun _ => rfl)
  have stream := SignedFieldWordStreamCm.exec A r.modulus r.ownLeading r.root p.initial p.initial atoms [] []
  have ready : ∀ i, SignedFieldWordStreamCm.start cfg (SignedFieldWordStreamCm.input atoms) [] [] i =
      read (wordPort i) := by
    intro i
    by_cases h : i = SignedFieldWordStreamCm.framesAt
    · subst i
      rw [wordPort, ite_eq_left rfl, show read (.inl (.inr ())) = chosenStore (.inr ()) from
        overlay_at selectLink s chosenStore (i := .inr ()) rfl]
      rfl
    · rw [wordPort, ite_eq_right h]
      have off : selectLink.fromSlot (.inr (.inl i)) = none :=
        injection_off _ _ (fun _ => Sum.inl_ne_inr)
      rw [show read (.inr (.inl i)) = s (.inr (.inl i)) from overlay_off selectLink s chosenStore off]
      rcases i with (_|(_|u))
      · rfl
      · rfl
      · cases u
        exact (h rfl).elim
  have wordsRun := sub wordLink wordPort (fun _ => rfl) stream ready
  let wordStore := SignedFieldWordStreamCm.start cfg [] (num++[]) (den++[])
  let built := overlay wordLink read wordStore
  have numCell : built (.inr (.inl SignedFieldWordStreamCm.numeratorOut)) = num := by
    have reached := overlay_at wordLink read wordStore (i := SignedFieldWordStreamCm.numeratorOut)
      (j := .inr (.inl SignedFieldWordStreamCm.numeratorOut)) (by simp [wordLink, wordPort, injection, SignedFieldWordStreamCm.numeratorOut, SignedFieldWordStreamCm.framesAt])
    rw [show built (.inr (.inl SignedFieldWordStreamCm.numeratorOut)) =
      wordStore SignedFieldWordStreamCm.numeratorOut from reached]
    exact List.append_nil _
  have denCell : built (.inr (.inl SignedFieldWordStreamCm.denominatorOut)) = den := by
    have reached := overlay_at wordLink read wordStore (i := SignedFieldWordStreamCm.denominatorOut)
      (j := .inr (.inl SignedFieldWordStreamCm.denominatorOut)) (by simp [wordLink, wordPort, injection, SignedFieldWordStreamCm.denominatorOut, SignedFieldWordStreamCm.framesAt])
    rw [show built (.inr (.inl SignedFieldWordStreamCm.denominatorOut)) =
      wordStore SignedFieldWordStreamCm.denominatorOut from reached]
    exact List.append_nil _
  have untouched (i : Writer) : built (.inr (.inr i)) = s (.inr (.inr i)) := by
    have apart : ∀ j, wordPort j ≠ .inr (.inr i) := by
      intro j h
      by_cases atFrames : j = SignedFieldWordStreamCm.framesAt
      · rw [wordPort, ite_eq_left atFrames] at h
        cases h
      · rw [wordPort, ite_eq_right atFrames] at h
        cases h
    exact (overlay_off wordLink read wordStore (injection_off _ _ apart)).trans
      (overlay_off selectLink s chosenStore (injection_off _ _ (fun _ => Sum.inl_ne_inr)))
  have packed := SignedFieldPacketWriterCm.exec A p (denominatorWords r.modulus r.ownLeading atoms)
    (r.denNonempty rows reply) rfl tail
  have packetRun := sub writerLink writerPort (fun _ => rfl) (m := built) packed (by
    rintro (i|i)
    · exact (untouched (.inl i)).symm
    · cases i with
      | numerator => exact numCell.symm
      | denominator => exact denCell.symm
      | forward => exact (untouched (.inr .forward)).symm
      | stem => exact (untouched (.inr .stem)).symm
      | packet => exact (untouched (.inr .packet)).symm)
  exact ⟨_, (chosen.seq wordsRun).seq packetRun, overlay_at writerLink _ _ (i := .inr .packet) rfl⟩

end SelectedSignedFieldPacketCm

#print axioms SelectedSignedFieldPacketCm.exec
