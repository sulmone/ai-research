module

public import SolverItineraryJoinCm
public import ReachedSignedEvaluatorCm
public import Batteries.Tactic.OpenPrivate
public import ArchivePrefixSolveCm
import all ArchivePrefixSolveCm

public section

/-! Expose the actual encoded matrix reply and copy it to the signed
archive evaluator. The original reply remains available for the field
and private scalar selectors. -/
noncomputable section
namespace SolverSignedJoinCm

open BitTape BitXCode BitTape.PreHit.Main
open BitTape.Packing
open SparseSolverField (width)
open BitSparseCost (canonical front)
open BandArchiveBookSurveyCm (Request rows localFee info input book row)
open private archives solver from ArchivePrefixSolveCm

set_option maxRecDepth 35000
set_option maxHeartbeats 5600000

/-- The book-backed solver returns the exact canonical reply for the
private-prefix mark and full-size vectors drawn on this stream. -/
theorem sparse_exec (residentBook : T) (rs : List Request) (limit retained : ℕ)
    (positive : 0 < retained) (fit : retained ≤ (rows rs).length)
    (context : TreeIO.width residentBook ≤ limit) (count : rs.length.size ≤ limit)
    (sameBook : ∀ req ∈ rs, book req = residentBook)
    (localFits : ∀ req ∈ rs, TreeIO.width (input req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ localFee req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let table := rows rs
    let w := MaterializedRecordEncoder.width table
    let n := Fintype.card (Fin table.length)
    let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id table).length)
    let before := BandArchiveBookSurveyCm.bank (TreeIO.tape (Survey.state residentBook 0 0))
      (MaterializedRecordEncoder.bank [] (Packing.batch input rs) [] [])
    let t := Packet.sample retained.log2 n cols (width n) stream cursor
    let P := LedgerWiedemannCm.rowPattern table (BandArchiveBookSurveyCm.rows_sorted rs)
    let mark := PrivatePrefixSparseCm.mark P positive fit t.1
    let seed := AutoField.seed mark
    let coins := Law.seeds seed P ((),t.2)
    let ans := (canonical seed P mark coins).reply
    ∃ after work,
      ArchivePrefixSolveCm.block.Exec (ArchivePrefixSolveCm.bank before (Mark.raw n cols w 0 [])
        (Compact.bin retained) []) after (LiteralSparsePacket.write t) work ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write t) ∧
      after SolverItineraryJoinCm.sparseAnswer = Validate.binary w ans ∧
      after SolverItineraryJoinCm.sparseStatus = [.bit ans.isSome] := by
  intro table w n cols before t P mark seed coins ans
  let es := Emit.pairs table 0
  let ready := MaterializedRecordEncoder.bank (TreeIO.tape (num w))
    (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
    (Compact.bin (Rank.order es).length)
  let encoded := BandArchiveBookSurveyCm.bank (TreeIO.tape (info residentBook rs).h) ready
  let old := Mark.raw n cols w 0 []
  let new := Pipeline.after seed P mark coins w
  have hm : Fintype.card (Fin table.length) ≤ 2^w := by simpa using (LedgerWiedemannCm.rowPattern_fit table).1
  have hn : Fintype.card (Fin (LatePublicSparseErasure.keys id table).length) ≤ 2^w := by
    simpa using (LedgerWiedemannCm.rowPattern_fit table).2
  have ⟨solved, cover⟩ := PreparedPrefixSolverCm.run P positive fit table
    (LedgerWiedemannCm.rowPattern_edges table (BandArchiveBookSurveyCm.rows_sorted rs)) hm hn stream cursor
  have read := archives.subrun (BandArchiveBookSurveyCm.physical residentBook rs limit context count sameBook localFits)
    (m := ArchivePrefixSolveCm.bank before old (Compact.bin retained) [])
    (s := ArchivePrefixSolveCm.bank encoded old (Compact.bin retained) [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · cases h
      · rfl
      · cases b <;> rfl)
  have run := solver.drawRun solved
    (m := ArchivePrefixSolveCm.bank encoded old (Compact.bin retained) [])
    (s := ArchivePrefixSolveCm.bank encoded new [] [])
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by
      rintro (((i | judge) | j) | b) off
      · cases off
      · cases judge; rfl
      · cases off
      · cases b <;> cases off)
  have joined := read.draw.seq run
  rw [List.nil_append] at joined
  exact ⟨_, _, joined, cover, rfl, rfl⟩

abbrev SignedTape := SelectedRationalRootsCm.Tape ReachedSignedEvaluatorCm.Arithmetic
abbrev Tape := ArchivePrefixSolveCm.Tape ⊕ SignedTape

@[expose] def bank (a : Store ArchivePrefixSolveCm.Tape Cell) (s : Store SignedTape Cell) : Store Tape Cell :=
  Sum.elim a s

private def replyCopy : Link Pad.Stack Tape where
  toSlot
    | .src => some (.inr (.inl (some .answer)))
    | .skeleton => some (.inl SolverItineraryJoinCm.sparseAnswer)
    | _ => none
  fromSlot
    | .inr (.inl (some .answer)) => some .src
    | .inl i => if i = SolverItineraryJoinCm.sparseAnswer then some .skeleton else none
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    rintro (x|((j|j)|j)) i h
    · change (if x = SolverItineraryJoinCm.sparseAnswer then some Pad.Stack.skeleton else none) = some i at h
      by_cases same : x = SolverItineraryJoinCm.sparseAnswer
      · subst x; simp at h; subst i; rfl
      · simp [same] at h
    · cases h
    · cases j <;> cases h; rfl
    · cases h

private def sparseLink : Link ArchivePrefixSolveCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def signedLink : Link SignedTape Tape where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def copy := replyCopy.call Pad.rule .start .done Pad.stopped
private def evaluate := signedLink.subcall ReachedSignedEvaluatorCm.block
private def idle := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw
private def accepted (v : View Tape Cell) : Bool := v (.inl SolverItineraryJoinCm.sparseStatus) == some (.bit true)
private def branch := Draw.Block.choose accepted (copy.seq evaluate).draw idle

def block (solverBlock : Draw.Block ArchivePrefixSolveCm.Tape) : Draw.Block Tape :=
  (sparseLink.drawSub solverBlock).seq branch

/-- Copy the already validated dependency, then run the signed evaluator
on those selected records. This leaves the original solver reply intact. -/
theorem reached {solverBlock : Draw.Block ArchivePrefixSolveCm.Tape}
    {start staged : Store ArchivePrefixSolveCm.Tape Cell} {before out : Store SignedTape Cell}
    {coins : List Bool} {work evalWork : ℕ}
    (solved : solverBlock.Exec start staged coins work)
    (pass : (staged SolverItineraryJoinCm.sparseStatus).head? = some (.bit true))
    (same : before (.inl (some .answer)) = staged SolverItineraryJoinCm.sparseAnswer)
    (signedExec : ReachedSignedEvaluatorCm.block.Exec before out evalWork) :
    (block solverBlock).Exec (bank start (SelectedItineraryRootsCm.blankReply before)) (bank staged out) coins
      (work+1+(3*(staged SolverItineraryJoinCm.sparseAnswer).length+4+1+evalWork+2)) := by
  let waiting := SelectedItineraryRootsCm.blankReply before
  have solve := sparseLink.drawRun solved (m := bank start waiting) (s := bank staged waiting)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have raw := Pad.runs [] (staged SolverItineraryJoinCm.sparseAnswer)
  simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.nil_append] at raw
  have copied := replyCopy.invoke Pad.stopped raw (m := bank staged waiting) (s := bank staged before)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | exact same.symm)
    (by
      rintro (_|((_|i)|_)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | cases h
      · rfl)
  have read := signedLink.subrun signedExec (m := bank staged before) (s := bank staged out)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have good : accepted (peek (bank staged waiting)) = true := by
    change ((staged SolverItineraryJoinCm.sparseStatus).head? == some (.bit true)) = true
    rw [pass]
    rfl
  have follow := Draw.Block.choose_yes (D := idle) (cond := accepted) good (copied.seq read).draw
  simpa only [block, branch, copy, evaluate, List.append_nil] using solve.seq follow

end SolverSignedJoinCm

#print axioms SolverSignedJoinCm.sparse_exec
#print axioms SolverSignedJoinCm.reached
