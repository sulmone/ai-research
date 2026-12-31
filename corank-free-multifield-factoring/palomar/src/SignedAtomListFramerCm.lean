/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedFieldRowSelectCm
public import BitTapeSweep
import all BitTapeSweep

@[expose] public section

/-! Read the physical list of selected signed atoms. Count unfinished
tree positions, and append a delimiter after each exact atom frame. -/
noncomputable section
namespace SignedAtomListFramerCm

open BitTape BitXCode BitTape.Packing
open BitYPrivate (listTree)
open ExpandedSignedSplitCm (SignedAtom signedAtomTree)

set_option maxHeartbeats 1100000
set_option maxRecDepth 26000

inductive Tape
  | source | pending | reverse
  deriving DecidableEq

inductive PC
  | next | atom | done | malformed
  deriving DecidableEq

instance : Fintype Tape := ⟨{.source, .pending, .reverse}, by intro i; cases i <;> simp⟩

instance : Fintype PC := ⟨{.next, .atom, .done, .malformed}, by intro q; cases q <;> simp⟩

def bank {A : Type} (source pending reverse : A) : Tape → A
  | .source => source
  | .pending => pending
  | .reverse => reverse

def rule : Rule Tape Cell PC
  | .next, view =>
    match view .source with
    | some (.bit false) => (.atom, bank .pop (.push .mark) .stay)
    | some (.bit true) => (.done, bank .pop .stay .stay)
    | _ => (.malformed, fun _ => .stay)
  | .atom, view =>
    if (view .pending).isNone then (.next, bank .stay .stay (.push .last))
    else match view .source with
      | some (.bit false) => (.atom, bank .pop (.push .mark) (.push (.bit false)))
      | some (.bit true) => (.atom, bank .pop .pop (.push (.bit true)))
      | _ => (.malformed, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)
  | .malformed, _ => (.malformed, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def block := (Sweep.identity Tape).call rule .next .done stopped

theorem atom (x : T) (tail prior : List Cell) (pending : ℕ) :
    Runs rule .atom
      (bank (TreeIO.tape x ++ tail) (Arena.tally (pending+1)) prior) .atom
      (bank tail (Arena.tally pending) ((TreeIO.tape x).reverse++prior)) (TreeIO.width x) := by
  induction x generalizing tail prior pending with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | pair a b ihA ihB =>
    let rest := TreeIO.tape a ++ TreeIO.tape b ++ tail
    have next : Runs rule .atom
        (bank (.bit false::rest) (Arena.tally (pending+1)) prior) .atom
        (bank rest (Arena.tally (pending+1+1)) (.bit false::prior)) 1 :=
      .one rfl (fun i => by cases i <;> rfl)
    have left := ihA (TreeIO.tape b++tail) (.bit false::prior) (pending+1)
    have right := ihB tail ((TreeIO.tape a).reverse ++ .bit false::prior) pending
    have read := (next.trans (by simpa only [rest, List.append_assoc] using left)).trans right
    simpa only [TreeIO.tape, TreeIO.word, bits, List.map_cons, List.map_append, List.reverse_cons,
      List.reverse_append, List.append_assoc, List.singleton_append, List.nil_append, TreeIO.pair_width,
      List.cons_append, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm, rest] using read

def source (es : List SignedAtom) := TreeIO.tape (listTree signedAtomTree es)
def stream (es : List SignedAtom) := batch signedAtomTree es

def price (es : List SignedAtom) :=
  (es.map (fun e => TreeIO.width (signedAtomTree e)+2)).sum+1

private theorem read (es : List SignedAtom) (tail prior : List Cell) :
    Runs rule .next (bank (source es ++ tail) [] prior) .done
      (bank tail [] ((stream es).reverse ++ prior)) (price es) := by
  induction es generalizing prior with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | cons e es ih =>
    let word := TreeIO.tape (signedAtomTree e)
    let body := source es ++ tail
    have begin : Runs rule .next (bank (.bit false::(word++body)) [] prior) .atom
        (bank (word++body) (Arena.tally 1) prior) 1 :=
      .one rfl (fun i => by cases i <;> rfl)
    have parsed := atom (signedAtomTree e) body prior 0
    have append : Runs rule .atom (bank body [] (word.reverse++prior)) .next
        (bank body [] (.last::(word.reverse++prior))) 1 :=
      .one rfl (fun i => by cases i <;> rfl)
    have rest := ih (.last::(word.reverse++prior))
    have all := ((begin.trans parsed).trans append).trans rest
    have framed : source (e::es) ++ tail = .bit false::(word++body) := by
      simp [source, word, body, listTree, TreeIO.tape, TreeIO.word, bits, List.append_assoc]
    have fee : 1 + TreeIO.width (signedAtomTree e) + 1 + price es = price (e::es) := by
      simp only [price, List.map_cons, List.sum_cons]
      omega
    rw [framed, ← fee]
    simpa only [stream, batch, List.flatMap_cons, Packing.segment, List.reverse_append, List.reverse_cons,
      List.reverse_singleton, List.reverse_nil, List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, word] using all

theorem exec (es : List SignedAtom) (tail prior : List Cell) :
    block.Exec (bank (source es++tail) [] prior) (bank tail [] ((stream es).reverse++prior)) (price es) :=
  (Sweep.identity Tape).invoke stopped (read es tail prior)
    (fun _ => rfl) (fun _ => rfl) (by intro _ h; cases h)

end SignedAtomListFramerCm

#print axioms SignedAtomListFramerCm.exec
