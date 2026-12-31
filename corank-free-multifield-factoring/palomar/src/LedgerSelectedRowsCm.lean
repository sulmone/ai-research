module

public import LedgerWiedemannCm
public import LedgerOrderedAnswerCm
public import BitTapePick
import all BitTapePick

public section

/-! Select the exact ledger bodies marked on Brown's binary answer tape
and frame them for the physical ordered reconstruction decoder. -/
namespace LedgerSelectedRowsCm

open BitTape
open ScaleRun (maskRow)

private inductive Tape where
  | source | reverse | out
  deriving DecidableEq

private instance : Fintype Tape := ⟨{.source, .reverse, .out}, by intro i; cases i <;> simp⟩

private inductive PC where
  | start | sep | body | rewind | done
  deriving DecidableEq

private instance : Fintype PC :=
  ⟨{.start, .sep, .body, .rewind, .done}, by intro i; cases i <;> simp⟩

private def bank (s r o : List Cell) : Store Tape Cell
  | .source => s
  | .reverse => r
  | .out => o

private def rule : Rule Tape Cell PC
  | .start, v =>
    if (v .source).isSome then
      (.sep, fun | .reverse => .push .mark | _ => .stay)
    else (.rewind, fun _ => .stay)
  | .sep, _ => (.body, fun | .reverse => .push .sep | _ => .stay)
  | .body, v =>
    match v .source with
    | none => (.rewind, fun _ => .stay)
    | some c =>
      (if c = .last then .start else .body,
        fun | .source => .pop | .reverse => .push c | .out => .stay)
  | .rewind, v =>
    match v .reverse with
    | none => (.done, fun _ => .stay)
    | some c => (.rewind, fun | .reverse => .pop | .out => .push c | _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

private theorem push_body (bs : List Bool) (rest reverse : List Cell) :
    Runs rule .body (bank (bits bs ++ .last :: rest) reverse []) .start
      (bank rest (.last :: (bits bs).reverse ++ reverse) []) (bs.length + 1) := by
  induction bs generalizing reverse with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b bs ih =>
    have tick : Runs rule .body (bank (bits (b::bs) ++ .last :: rest) reverse []) .body
        (bank (bits bs ++ .last :: rest) (.bit b :: reverse) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [bits, List.reverse_cons, List.append_assoc, Nat.add_comm] using tick.trans (ih (.bit b :: reverse))

private theorem rewind (reverse out : List Cell) :
    Runs rule .rewind (bank [] reverse out) .done (bank [] [] (reverse.reverse ++ out))
      (reverse.length + 1) := by
  induction reverse generalizing out with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c reverse ih =>
    have tick : Runs rule .rewind (bank [] (c::reverse) out) .rewind
        (bank [] reverse (c::out)) 1 := Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm] using tick.trans (ih (c::out))

@[expose] def framed (rows : List (List Cell)) := MaterializedLedgerDecode.frame 0 (rows.map fun cs => (0, cs))

@[expose] def bodies (rows : List (List Cell)) := Pick.bodies MaterializedLedgerDecode.encodePayload rows

@[expose] def price (rows : List (List Cell)) :=
  (rows.map fun cs => (MaterializedLedgerDecode.encodePayload cs).length + 3).sum + (framed rows).length + 2

private theorem framed_cons (cs : List Cell) (rows : List (List Cell)) :
    framed (cs::rows) = .mark :: .sep :: (bits (MaterializedLedgerDecode.encodePayload cs) ++ .last :: framed rows) := by
  simp [framed, MaterializedLedgerDecode.frame, BitTape.input, BitTape.block, stage, pack, high, low, digits, bits]

private theorem framing (rows : List (List Cell)) (r : List Cell) :
    Runs rule .start (bank (bodies rows) r []) .done (bank [] [] (r.reverse ++ framed rows))
      (price rows + r.length) := by
  induction rows generalizing r with
  | nil =>
    have tick : Runs rule .start (bank [] r []) .rewind (bank [] r []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (tick.trans (rewind r [])).mono (by simp [price, framed, MaterializedLedgerDecode.frame, input, block]; omega)
  | cons cs rows ih =>
    let bs := MaterializedLedgerDecode.encodePayload cs
    let s := bits bs ++ .last :: bodies rows
    have tick : Runs rule .start (bank s r []) .sep (bank s (.mark::r) []) 1 := by
      have hit : (peek (bank s r []) .source).isSome = true := by
        simp [peek, bank, s]
      apply Runs.one
      · simp [rule, hit]
      · intro i; cases i <;> simp [rule, hit, bank, Cmd.act]
    have tag : Runs rule .sep (bank s (.mark::r) []) .body (bank s (.sep::.mark::r) []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have done := ((tick.trans tag).trans (push_body bs (bodies rows) (.sep::.mark::r))).trans
      (ih (.last :: (bits bs).reverse ++ .sep::.mark::r))
    rw [framed_cons]
    simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc,
      List.singleton_append] at done ⊢
    have opening : bodies (cs::rows) = s := by simp [bodies, Pick.bodies, maskRow, s, bs, List.append_assoc]
    rw [opening]
    apply done.mono
    simp only [price, List.map_cons, List.sum_cons, framed_cons, List.length_cons, List.length_append,
      bits, List.length_map, List.length_reverse, bs]
    omega

private def framedLink : Link Tape (Option Pick.Stack) where
  toSlot | .source => some (some .rows) | .reverse => none | .out => some none
  fromSlot | some .rows => some .source | none => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    intro j i h
    cases j with
    | none => cases h; rfl
    | some j => cases j <;> cases h; rfl

private def pickLink : Link Pick.Stack (Option Pick.Stack) where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def store (framed : List Cell) (pick : Store Pick.Stack Cell) : Store (Option Pick.Stack) Cell
  | none => framed
  | some i => pick i

def block : Block (Option Pick.Stack) :=
  (pickLink.subcall (Pick.strip.seq Pick.pick)).seq (framedLink.call rule .start .done stopped)

@[expose] def chosen (rows : List (List Cell)) (reply : Pick.Answer) := Pick.chosen rows (reply.getD [])

@[expose] def source (rows : List (List Cell)) := Pick.archive 0 (fun _ => none) MaterializedLedgerDecode.encodePayload rows

def input (w : ℕ) (rows : List (List Cell)) (reply : Pick.Answer) := store [] (Pick.initial w (source rows) reply)

def output (rows : List (List Cell)) (reply : Pick.Answer) := store (framed (chosen rows reply))
  (Pick.bank (source rows) [] [.bit reply.isSome] [] [])

@[expose] def selectionPrice (w : ℕ) (rows : List (List Cell)) (reply : Pick.Answer) :=
  2*((reply.getD []).length*(w+4))+2+1+Pick.Filter.price (reply.getD []).length rows.length (source rows).length+
    1+price (chosen rows reply)

theorem exec (w : ℕ) (rows : List (List Cell)) (reply : Pick.Answer) :
    block.Exec (input w rows reply) (output rows reply) (selectionPrice w rows reply) := by
  let started := Pick.initial w (source rows) reply
  let picked := Pick.bank (source rows) [] [.bit reply.isSome] (bodies (chosen rows reply)) []
  have select := Pick.pick_run 0 (fun _ => none) MaterializedLedgerDecode.encodePayload rows
    (reply.getD []) [.bit reply.isSome]
  dsimp only at select
  have id_nil : (Pick.chosen rows (reply.getD [])).filterMap (fun _ => (none : Option ℕ)) = [] := by
    simp
  rw [id_nil] at select
  have selected := pickLink.subrun ((Pick.strip_run w (source rows) reply).seq select)
    (m := store [] started) (s := store [] picked)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|i) h <;> first | rfl | cases h)
  have frame := framing (chosen rows reply) []
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at frame
  have framed := framedLink.invoke stopped frame
    (m := store [] picked) (s := output rows reply)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_|i) h
      · cases h
      · cases i <;> first | rfl | cases h)
  exact selected.seq framed

end LedgerSelectedRowsCm

#print axioms LedgerSelectedRowsCm.exec
