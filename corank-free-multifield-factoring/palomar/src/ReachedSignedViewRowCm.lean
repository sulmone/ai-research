/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedAtomListFramerCm
public import SignedViewPayloadCm
public import PostPeelSignedArchiveCm
public import ExpandedRadixRecoveryCm
public import BitTapeOrderWord
import all BitTapeOrderWord

public section

/-! Compile one occupied row of the retained post-peel archive into
the actual picker record for a resident canonical field ID. -/
noncomputable section
namespace ReachedSignedViewRowCm

open BitTape BitXCode BitYCost BitTape.Order BitTape.Packing
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedRadixRecoveryCm (injection)
open scoped Classical

set_option maxHeartbeats 2100000
set_option maxRecDepth 28500

inductive Extra
  | field | unread | tmp | reverse | pending | views
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.field, .unread, .tmp, .reverse, .pending, .views}, by intro i; cases i <;> simp⟩

abbrev Tape := Pair.Port ⊕ Extra

@[expose] def bank (p : Store Pair.Port Cell) (field unread tmp reverse pending views : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr .field => field
  | .inr .unread => unread
  | .inr .tmp => tmp
  | .inr .reverse => reverse
  | .inr .pending => pending
  | .inr .views => views

@[expose] def start (field unread views : List Cell) :=
  bank (Pair.setup [] [] [] [.bit true]) field unread [] [] [] views

@[expose] def frame (r : SignedRow) := Packing.segment (PostPeelSignedArchiveCm.frame r)
@[expose] def atoms (field : ℕ) (r : SignedRow) := SignedFieldRowSelectCm.fieldAtoms field r

private def projectBody : T :=
  .mk (.snd (.fst (.app (.literal SignedFieldRowSelectCm.program) T.arg))) (.literal (.bit true))

private def project : T := .pair projectBody .nil

@[expose] def projectSteps (field : ℕ) (r : SignedRow) :=
  SignedFieldRowSelectCm.steps field r + 15

private theorem projected (field : ℕ) (r : SignedRow) :
    Call project (SignedFieldRowSelectCm.input field r)
      (.pair (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree (atoms field r)) (.bit true))
      (projectSteps field r) := by
  apply Call.body
  let env := TreeIO.frame projectBody (SignedFieldRowSelectCm.input field r) .nil
  have arg : Within T.arg env (SignedFieldRowSelectCm.input field r) 2 := Within.arg
  have call := (SignedFieldRowSelectCm.counted field r).run Within.literal arg
  exact (call.left.right.mk Within.literal).mono (by unfold projectSteps; omega)

private def loadLink : Link Add.Port Tape where
  toSlot | .x => some (.inr .unread) | .y => some (.inl .x) | .out => none
  fromSlot | .inr .unread => some .x | .inl .x => some .y | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h; cases i <;> cases h; rfl; cases i <;> cases h; rfl

private def treeLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h; cases h; rfl; cases h

private def sourceLink := injection (J := Tape) (fun
  | SignedAtomListFramerCm.Tape.source => .inl .x
  | .pending => .inr .pending
  | .reverse => .inr .reverse) (by intro i j h; cases i <;> cases j <;> first | rfl | cases h)

private def payloadLink := injection (J := Tape) (fun b : Bool =>
  if b then .inr .views else .inr .tmp) (by intro i j h; cases i <;> cases j <;> first | rfl | cases h)

private def route (s t : Tape) : Bool → Tape | false => s | true => t
private def wire (s t : Tape) (apart : s ≠ t) := injection (route s t) (by
  intro i j h; cases i <;> cases j <;> first | rfl | exact (apart h).elim | exact (apart h.symm).elim)
private def turn (s t : Tape) (apart : s ≠ t) :=
  (wire s t apart).subcall PrivateRowChronologyCm.flush

private theorem turn_exec (s t : Tape) (apart : s ≠ t) (x y : Store Tape Cell)
    (wrote : y t = (x s).reverse ++ x t) (clear : y s = [])
    (same : ∀ i, i ≠ s → i ≠ t → x i = y i) :
    (turn s t apart).Exec x y ((x s).length+1) := by
  have turnRun := PrivateRowChronologyCm.flush_exec (x s).reverse (x t)
  rw [List.reverse_reverse, List.length_reverse] at turnRun
  apply (wire s t apart).subrun turnRun
  · intro b; cases b <;> rfl
  · intro b; cases b; exact clear.symm; exact wrote.symm
  · intro i h
    apply same i
    · intro eq; subst i
      have found := (wire s t apart).forward false s rfl
      rw [found] at h
      cases h
    · intro eq; subst i
      have found := (wire s t apart).forward true t rfl
      rw [found] at h
      cases h

private def reader := loadLink.subcall (Stream.Shift.action (.read false))
private def copy := Block.copy (.inr .field : Tape) (.inr .tmp) (by decide)
private def reverseKey := turn (.inr .tmp) (.inr .reverse) (by decide)
private def prependField := turn (.inr .reverse) (.inl .x) (by nofun)
private def root := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inl .x => .push (.bit false) | _ => .stay)
private def filter := treeLink.subcall (TreeIO.body project)
private def atomsOut := sourceLink.subcall SignedAtomListFramerCm.block
private def orient := turn (.inr .reverse) (.inr .tmp) (by decide)
private def encode := payloadLink.subcall SignedViewPayloadCm.block

def load := ((((reader.seq copy).seq reverseKey).seq prependField).seq root)
def output := ((filter.seq atomsOut).seq orient).seq encode
def block := load.seq output

@[expose] def readPrice (r : SignedRow) := 2*TreeIO.width (PostPeelSignedArchiveCm.frame r)+2
@[expose] def loadPrice (field : ℕ) (r : SignedRow) :=
  readPrice r + 1 + (3*TreeIO.width (num field)+4) + 1 + (TreeIO.width (num field)+1) + 1 +
    (TreeIO.width (num field)+1) + 1 + 1

@[expose] def view (field : ℕ) (r : SignedRow) := SignedAtomListFramerCm.stream (atoms field r)
@[expose] def encoded (field : ℕ) (r : SignedRow) := SignedViewPayloadCm.frame (view field r)

def filterPrice (field : ℕ) (r : SignedRow) :=
  TreeIO.bill project (SignedFieldRowSelectCm.input field r)
    (BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree (atoms field r)) true (projectSteps field r)

def outputPrice (field : ℕ) (r : SignedRow) :=
  filterPrice field r + 1 + SignedAtomListFramerCm.price (atoms field r) + 1 +
    ((view field r).length+1) + 1 + (3*(view field r).length+2)

def price (field : ℕ) (r : SignedRow) := loadPrice field r + 1 + outputPrice field r

private theorem read_exec (field : ℕ) (r : SignedRow) (rest prior : List Cell) :
    reader.Exec (start (TreeIO.tape (num field)) (frame r++rest) prior)
      (bank (TreeIO.state (PostPeelSignedArchiveCm.frame r) true)
        (TreeIO.tape (num field)) rest [] [] [] prior) (readPrice r) := by
  let x := PostPeelSignedArchiveCm.frame r
  let word := TreeIO.word x
  have down := Stream.Shift.read false word rest [] []
  simp only [Stream.Shift.saving, Bool.false_eq_true, ite_false, List.append_nil] at down
  have up := Stream.Shift.back rest [] [] ((bits word).reverse)
  have both := down.trans up
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, bits, List.length_map] at both
  have read : (Stream.Shift.action (.read false)).Exec (Add.bank (frame r++rest) [] [])
      (Add.bank rest (TreeIO.tape x) []) (readPrice r) := by
    change (Stream.Shift.action (.read false)).Exec (Add.bank (frame r++rest) [] [])
      (Add.bank rest (bits word) []) (2*word.length+2)
    have eq : frame r++rest = bits word ++ .last::rest := by simp [frame, Packing.segment, word, TreeIO.tape, x, List.append_assoc]
    rw [eq]
    exact (Stream.Shift.act both).mono (by omega)
  exact loadLink.subrun read (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
    rintro (i|i) h <;> cases i <;> first | rfl | cases h)

theorem loaded (field : ℕ) (r : SignedRow) (rest prior : List Cell) :
    load.Exec (start (TreeIO.tape (num field)) (frame r++rest) prior)
      (bank (TreeIO.state (SignedFieldRowSelectCm.input field r) true)
        (TreeIO.tape (num field)) rest [] [] [] prior) (loadPrice field r) := by
  let fieldTree := TreeIO.tape (num field)
  let x := PostPeelSignedArchiveCm.frame r
  let raw := TreeIO.tape x
  let row := TreeIO.state x true
  let a := bank row fieldTree rest [] [] [] prior
  let b := bank row fieldTree rest fieldTree [] [] prior
  let c := bank row fieldTree rest [] fieldTree.reverse [] prior
  let d := bank (Pair.setup (fieldTree++raw) [] [] [.bit true]) fieldTree rest [] [] [] prior
  let done := bank (TreeIO.state (SignedFieldRowSelectCm.input field r) true) fieldTree rest [] [] [] prior
  have read := read_exec field r rest prior
  have copied := Block.copy_exec (.inr .field : Tape) (.inr .tmp) (by decide)
    (m := a) (s := b) rfl rfl rfl (by
      rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have reverse := turn_exec (.inr .tmp) (.inr .reverse) (by decide) b c
    (by change fieldTree.reverse = fieldTree.reverse ++ []; simp) rfl (by
      rintro (i|i) h k <;> cases i <;> first | rfl | exact (h rfl).elim | exact (k rfl).elim)
  have joined := turn_exec (.inr .reverse) (.inl .x) (by nofun) c d
    (by change fieldTree++raw = fieldTree.reverse.reverse++raw; rw [List.reverse_reverse])
    rfl (by rintro (i|i) h k <;> cases i <;> first | rfl | exact (h rfl).elim | exact (k rfl).elim)
  have stamped : root.Exec d done 1 := Order.Control.exec _ _ _ (by
    rintro (i|i)
    · cases i with
      | x => simp [d, done, bank, fieldTree, raw, x, TreeIO.state, TreeIO.tape, TreeIO.word,
          SignedFieldRowSelectCm.input, PostPeelSignedArchiveCm.frame, Cmd.act, Pair.setup, bits]
      | arg | first | second => rfl
    · cases i <;> rfl)
  have first := (((read.seq copied).seq reverse).seq joined).seq stamped
  simpa only [load, copy, reverseKey, prependField, loadPrice, fieldTree, a, b, c, bank, List.length_reverse,
    TreeIO.tape_len] using first

theorem output_exec (field : ℕ) (r : SignedRow) (rest prior : List Cell) :
    output.Exec (bank (TreeIO.state (SignedFieldRowSelectCm.input field r) true)
      (TreeIO.tape (num field)) rest [] [] [] prior)
      (start (TreeIO.tape (num field)) rest ((encoded field r).reverse++prior)) (outputPrice field r) := by
  let fieldTree := TreeIO.tape (num field)
  let ls := BitYPrivate.listTree ExpandedSignedSplitCm.signedAtomTree (atoms field r)
  let a := bank (TreeIO.state (SignedFieldRowSelectCm.input field r) true) fieldTree rest [] [] [] prior
  let b := bank (TreeIO.state ls true) fieldTree rest [] [] [] prior
  let c := bank (Pair.setup [] [] [] [.bit true]) fieldTree rest [] (view field r).reverse [] prior
  let d := bank (Pair.setup [] [] [] [.bit true]) fieldTree rest (view field r) [] [] prior
  let done := start fieldTree rest ((encoded field r).reverse++prior)
  have extracted := treeLink.subrun (TreeIO.one (projected field r))
    (m := a) (s := b) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h; cases h; cases i <;> rfl)
  have framed := sourceLink.subrun (SignedAtomListFramerCm.exec (atoms field r) [] [])
    (m := b) (s := c) (by intro i; cases i; exact List.append_nil _; rfl; rfl)
    (by intro i; cases i; rfl; rfl; exact List.append_nil _) (by
      rintro (i|i) off
      · cases i
        · have seen := sourceLink.forward .source (.inl .x) rfl
          rw [seen] at off
          cases off
        · rfl
        · rfl
        · rfl
      · cases i with
        | pending =>
          have seen := sourceLink.forward .pending (.inr .pending) rfl
          rw [seen] at off
          cases off
        | reverse =>
          have seen := sourceLink.forward .reverse (.inr .reverse) rfl
          rw [seen] at off
          cases off
        | field | unread | tmp | views => rfl)

  have oriented := turn_exec (.inr .reverse) (.inr .tmp) (by decide) c d
    (by change view field r = (view field r).reverse.reverse ++ []; simp) rfl (by
      rintro (i|i) h k <;> cases i <;> first | rfl | exact (h rfl).elim | exact (k rfl).elim)
  have packed := payloadLink.subrun (SignedViewPayloadCm.exec (view field r) prior) (m := d) (s := done)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|i) h
      · cases i <;> rfl
      · cases i with
        | tmp =>
          have seen := payloadLink.forward false (.inr .tmp) rfl
          rw [seen] at h
          cases h
        | views =>
          have seen := payloadLink.forward true (.inr .views) rfl
          rw [seen] at h
          cases h
        | field | unread | reverse | pending => rfl)

  have all := ((extracted.seq framed).seq oriented).seq packed
  simpa only [output, filter, atomsOut, orient, encode, outputPrice, filterPrice, c, d, bank,
    List.length_reverse] using all

theorem exec (field : ℕ) (r : SignedRow) (rest prior : List Cell) :
    block.Exec (start (TreeIO.tape (num field)) (frame r++rest) prior)
      (start (TreeIO.tape (num field)) rest ((encoded field r).reverse++prior)) (price field r) :=
  (loaded field r rest prior).seq (output_exec field r rest prior)

end ReachedSignedViewRowCm

#print axioms ReachedSignedViewRowCm.exec
