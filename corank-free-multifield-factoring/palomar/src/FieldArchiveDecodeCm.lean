module

public import LiveSharedPoolCm

@[expose] public section

/-! Reframe concatenated self-delimiting coefficient replies as a
serialized list. Count the unfinished positions of each tree. -/
namespace FieldArchiveDecodeCm

open BitTape BitXCode

inductive Tape where
  | source | pending | reverse | output
  deriving DecidableEq

instance : Fintype Tape :=
  ⟨{.source, .pending, .reverse, .output}, by intro i; cases i <;> simp⟩

inductive PC where
  | next | read | rewind | done | invalid
  deriving DecidableEq

instance : Fintype PC :=
  ⟨{.next, .read, .rewind, .done, .invalid}, by intro i; cases i <;> simp⟩

def bank {A : Type} (source pending reverse output : A) : Tape → A
  | .source => source
  | .pending => pending
  | .reverse => reverse
  | .output => output

def rule : Rule Tape Cell PC
  | .next, view =>
    if (view .source).isSome then
      (.read, bank .stay (.push .mark) (.push (.bit false)) .stay)
    else (.rewind, bank .stay .stay (.push (.bit true)) .stay)
  | .read, view =>
    if (view .pending).isNone then (.next, fun _ => .stay)
    else
      match view .source with
      | some (.bit false) => (.read, bank .pop (.push .mark) (.push (.bit false)) .stay)
      | some (.bit true) => (.read, bank .pop .pop (.push (.bit true)) .stay)
      | _ => (.invalid, fun _ => .stay)
  | .rewind, view =>
    match view .reverse with
    | some c => (.rewind, bank .stay .stay .pop (.push c))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)
  | .invalid, _ => (.invalid, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem tree (x : T) (tail prior : List Cell) (pending : ℕ) :
    Runs rule .read
      (bank (TreeIO.tape x ++ tail) (Arena.tally (pending + 1)) prior []) .read
      (bank tail (Arena.tally pending) ((TreeIO.tape x).reverse ++ prior) []) (TreeIO.width x) := by
  induction x generalizing tail prior pending with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | pair left right ihL ihR =>
    let rest := TreeIO.tape left ++ TreeIO.tape right ++ tail
    have consumeRoot : Runs rule .read
        (bank (Cell.bit false :: rest) (Arena.tally (pending + 1)) prior []) .read
        (bank rest (Arena.tally (pending + 1 + 1)) (.bit false :: prior) []) 1 :=
      .one rfl (fun i => by cases i <;> rfl)
    have leftRead := ihL (TreeIO.tape right ++ tail) (.bit false :: prior) (pending + 1)
    have rightRead := ihR tail ((TreeIO.tape left).reverse ++ .bit false :: prior) pending
    have joined := ((consumeRoot.mono (by decide : 1 ≤ 1)).trans
      (by simpa only [rest, List.append_assoc] using leftRead)).trans rightRead
    simpa only [TreeIO.tape, TreeIO.word, bits, List.map_cons, List.map_append, List.reverse_cons,
      List.reverse_append, List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, TreeIO.pair_width,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, rest] using joined

def listTree (xs : List T) := xs.foldr T.pair .nil
def archive (xs : List T) := xs.flatMap TreeIO.tape

private theorem appendRecord (x : T) (xs : List T) (prior : List Cell) :
    Runs rule .next (bank (archive (x :: xs)) [] prior []) .next
      (bank (archive xs) [] ((TreeIO.tape x).reverse ++ .bit false :: prior) [])
      (TreeIO.width x + 2) := by
  have begins : (archive (x :: xs)).head?.isSome = true := by cases x <;> rfl
  have begin : Runs rule .next (bank (archive (x :: xs)) [] prior []) .read
      (bank (archive (x :: xs)) (Arena.tally 1) (.bit false :: prior) []) 1 := by
    apply Runs.one
    · simp only [rule, peek, bank, begins, ite_true]
    · intro i
      cases i <;> simp only [rule, peek, bank, begins, ite_true, Cmd.act, Arena.tally, List.replicate_succ, List.replicate_zero]
  have consume := tree x (archive xs) (.bit false :: prior) 0
  have exit : Runs rule .read (bank (archive xs) [] ((TreeIO.tape x).reverse ++ .bit false :: prior) [])
      .next (bank (archive xs) [] ((TreeIO.tape x).reverse ++ .bit false :: prior) []) 1 :=
    .one rfl (fun i => by cases i <;> rfl)
  exact ((begin.trans consume).trans exit).mono (by omega)


private theorem collect (xs : List T) (prior : List Cell) :
    Runs rule .next (bank (archive xs) [] prior []) .rewind
      (bank [] [] ((TreeIO.tape (listTree xs)).reverse ++ prior) [])
      (TreeIO.width (listTree xs) + xs.length) := by
  induction xs generalizing prior with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    have joined := (appendRecord x xs prior).trans (ih ((TreeIO.tape x).reverse ++ .bit false :: prior))
    have cost : TreeIO.width x + 2 + (TreeIO.width (listTree xs) + xs.length) =
        TreeIO.width (listTree (x :: xs)) + (x :: xs).length := by
      simp only [listTree, List.foldr_cons, TreeIO.pair_width, List.length_cons]
      omega
    rw [← cost]
    simpa only [listTree, List.foldr_cons, TreeIO.tape, TreeIO.word, bits, List.map_cons,
      List.map_append, List.reverse_cons, List.reverse_append, List.singleton_append, List.append_assoc]
      using joined

private theorem flush (rev out : List Cell) :
    Runs rule .rewind (bank [] [] rev out) .done (bank [] [] [] (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact .one rfl (fun i => by cases i <;> rfl)
  | cons c rev ih =>
    have top : Runs rule .rewind (bank [] [] (c :: rev) out) .rewind (bank [] [] rev (c :: out)) 1 :=
      .one rfl (fun i => by cases i <;> rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using top.trans (ih (c :: out))

def block := (Sweep.identity Tape).call rule .next .done stopped

theorem run (xs : List T) :
    block.Exec (bank (archive xs) [] [] []) (bank [] [] [] (TreeIO.tape (listTree xs)))
      (2 * TreeIO.width (listTree xs) + xs.length + 1) := by
  have first := collect xs []
  rw [List.append_nil] at first
  have last := flush (TreeIO.tape (listTree xs)).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, TreeIO.tape_len] at last
  apply (Sweep.identity Tape).invoke stopped ((first.trans last).mono (by omega))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

end FieldArchiveDecodeCm

#print axioms FieldArchiveDecodeCm.run
