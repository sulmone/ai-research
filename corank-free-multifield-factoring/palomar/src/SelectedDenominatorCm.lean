module

public import SelectedRationalRootsCm
public import BitTapeOrderFieldFold
import all BitTapeOrderFieldFold

public section

/-! Produce a field denominator using one leading coefficient per
selected atom, then write it into the field descriptor's last group. -/
namespace SelectedDenominatorCm

open BitTape BitTape.Order
open BitTape.Order.Stream (word words)
open MainInternalRequestLoop (Atom)
open LiteralPublicOrder (Word initial initial_length)
open BitPublicOrderClock
open SelectedRationalRootsCm (chosen)

@[expose] def atoms (rows : List (List Atom)) (reply : Pick.Answer) := (chosen rows reply).flatten

@[expose] def view (l : Word) (a : ℤ) (rows : List (List Atom)) := rows.map (fun xs => words (Field.factors l a xs))

@[expose] def denominator (A : ℕ) (l : Word) (a : ℤ) (rows : List (List Atom)) (reply : Pick.Answer) : Word :=
  (Field.productsRun A l a (atoms rows reply)).1.2

theorem serialized (l : Word) (a : ℤ) (rows : List (List Atom)) (reply : Pick.Answer) :
    (LedgerSelectedRowsCm.chosen (view l a rows) reply).flatten = words (Field.factors l a (atoms rows reply)) := by
  rw [view, SelectedRationalRootsCm.chosen_map, atoms]
  induction chosen rows reply with
  | nil => rfl
  | cons xs rs ih =>
    simp only [List.map_cons, List.flatten_cons, Field.factors, List.map_append, words, List.flatMap_append] at ih ⊢
    exact congrArg (fun r => _ ++ r) ih

@[expose] def product := SelectedRationalRootsCm.block Add.Port.y Stream.fold

@[expose] def cost (A w : ℕ) (l : Word) (a : ℤ) (rows : List (List Atom)) (reply : Pick.Answer) :=
  SelectedRationalRootsCm.fee w (view l a rows) reply
    (36 * (productRun A l (Field.factors l a (atoms rows reply)) (initial l.length 1)).2)

theorem exec (A w : ℕ) (l : Word) (a : ℤ) (rows : List (List Atom)) (reply : Pick.Answer)
    (pos : 0 < l.length) :
    let rowsTape := view l a rows
    product.Exec
      (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w rowsTape reply)
        (Add.bank (word (initial l.length 1)) [] (word l)))
      (SelectedRationalRootsCm.bank (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output rowsTape reply))
        (Add.bank (word (denominator A l a rows reply)) [] (word l))) (cost A w l a rows reply) := by
  intro rowsTape
  have initial_ne (b : ℤ) : initial l.length b ≠ [] := by
    intro e
    have size := initial_length l.length b
    rw [e, List.length_nil] at size
    omega
  have factors_ne : ∀ q ∈ Field.factors l a (atoms rows reply), q ≠ [] := by
    intro q h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact initial_ne a
  apply SelectedRationalRootsCm.selected_exec .y Stream.fold w rowsTape reply
    (ready := Add.bank (word (initial l.length 1)) (words (Field.factors l a (atoms rows reply))) (word l))
  · rfl
  · exact (serialized l a rows reply).symm
  · intro i h; cases i <;> first | rfl | exact (h rfl).elim
  · exact Stream.product_exec A l (initial l.length 1) _ pos (initial_ne 1) factors_ne

inductive Extra where
  | reverseStem | descriptor
  deriving DecidableEq

@[expose] instance : Fintype Extra := ⟨{.reverseStem, .descriptor}, by intro i; cases i <;> simp⟩

abbrev Tape := SelectedRationalRootsCm.Tape Add.Port ⊕ Extra

@[expose] def bank (s : Store (SelectedRationalRootsCm.Tape Add.Port) Cell) (stem out : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr .reverseStem => stem
  | .inr .descriptor => out

private def productLink : Link (SelectedRationalRootsCm.Tape Add.Port) Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def partLink (header : Bool) : Link Add.Port Tape where
  toSlot
    | .x => if header then some (.inr .reverseStem) else some (.inl (.inr .x))
    | .y => some (.inr .descriptor)
    | .out => none
  fromSlot
    | .inr .reverseStem => if header then some .x else none
    | .inr .descriptor => some .y
    | .inl (.inr .x) => if header then none else some .x
    | _ => none
  forward := by intro i j h; cases i <;> cases header <;> cases h <;> rfl
  backward := by
    rintro ((j|j)|j) i h
    · cases h
    · cases j <;> cases header <;> cases h
      rfl
    · cases j <;> cases header <;> cases h
      all_goals rfl

private def putPart (header : Bool) := (partLink header).subcall (Stream.Shift.action (.turn false))

def packet := ((productLink.subcall product).seq (putPart false)).seq (putPart true)

/-- Finish a descriptor on tape. The caller can load the first four
field groups as `stem`; the denominator group is written by this block. -/
theorem packet_exec (A w : ℕ) (l : Word) (a : ℤ) (rows : List (List Atom)) (reply : Pick.Answer)
    (pos : 0 < l.length) (stem tail : List Cell) :
    let rowsTape := view l a rows
    let done := SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output rowsTape reply)
    let den := word (denominator A l a rows reply)
    packet.Exec
      (bank (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w rowsTape reply)
        (Add.bank (word (initial l.length 1)) [] (word l))) stem.reverse (.sep::tail))
      (bank (SelectedRationalRootsCm.bank done (Add.bank [] [] (word l))) [] (stem ++ den.reverse ++ .sep::tail))
      (cost A w l a rows reply + 1 + (den.length+1) + 1 + (stem.length+1)) := by
  intro rowsTape done den
  let h := SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w rowsTape reply)
    (Add.bank (word (initial l.length 1)) [] (word l))
  let doneBank := SelectedRationalRootsCm.bank done (Add.bank [] [] (word l))
  let pending := SelectedRationalRootsCm.bank done (Add.bank den [] (word l))
  have folded := productLink.subrun (exec A w l a rows reply pos)
    (m := bank h stem.reverse (.sep::tail)) (s := bank pending stem.reverse (.sep::tail))
    (by intro i; rfl) (by intro i; rfl) (by
      rintro (i|i) h
      · cases h
      · cases i <;> rfl)
  have appended := (partLink false).subrun (Stream.Shift.turn_exec den (.sep::tail) [])
    (m := bank pending stem.reverse (.sep::tail))
    (s := bank doneBank stem.reverse (den.reverse ++ .sep::tail))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro ((i|i)|i) h <;> first | rfl | cases i <;> first | rfl | cases h)
  have next := Stream.Shift.turn_exec stem.reverse (den.reverse ++ .sep::tail) []
  rw [List.reverse_reverse, List.length_reverse, ← List.append_assoc] at next
  have complete := (partLink true).subrun next
    (m := bank doneBank stem.reverse (den.reverse ++ .sep::tail))
    (s := bank doneBank [] (stem ++ den.reverse ++ .sep::tail))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((i|i)|i) h
      · rfl
      · rfl
      · cases i <;> cases h)
  exact (folded.seq appended).seq complete

end SelectedDenominatorCm

#print axioms SelectedDenominatorCm.exec
#print axioms SelectedDenominatorCm.packet_exec
