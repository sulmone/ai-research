module

public import CompletedChronologicalSparseCm
public import ChronologicalRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all ChronologicalRecoveryCm
public import ReachedRecoverStageCm
import all ReachedRecoverStageCm

public section

/-! Share the completed sparse solver's reply and status with signed
recovery. An unready or failed sparse call returns Compact's empty result. -/
noncomputable section
namespace CompletedChronologicalRecoveryCm

open BitTape
open MainInternalChildLoop (Outcome)
open private port from ChronologicalRecoveryCm
open ReachedRecoverStageCm (factorPort statusPort replyPort)
open private status returnFactor pushStatus returned from ReachedRecoverStageCm

set_option maxRecDepth 35000
set_option maxHeartbeats 800000

abbrev Sparse := CompletedChronologicalSparseCm.Tape
abbrev Recovery := ReachedRecoverStageCm.Tape
abbrev Pub := ReachedRecoverStageCm.Pub
abbrev Itinerary := ReachedRecoverStageCm.Itinerary
abbrev Tape := Recovery ⊕ (Option (Fin 3) ⊕ CompletedChronologicalSparseCm.Aux)

private def sparseLink : Link Sparse Tape where
  toSlot
    | .inl (.inl (.inl i)) => some (.inl (port i))
    | .inl (.inl (.inr w)) => some (.inr (.inl (some w)))
    | .inl (.inr ()) => some (.inr (.inl none))
    | .inr a => some (.inr (.inr a))
  fromSlot
    | .inl (.inr (.inl (.inl (.inl i)))) => some (.inl (.inl (.inl i)))
    | .inr (.inl (some w)) => some (.inl (.inl (.inr w)))
    | .inr (.inl none) => some (.inl (.inr ()))
    | .inr (.inr a) => some (.inr a)
    | _ => none
  forward := by rintro (((_ | _) | _) | _) j h <;> cases h <;> rfl
  backward := by rintro ((_ | (((_ | _) | _) | _)) | ((_ | _) | _)) i h <;> cases h <;> rfl

private def recoveryLink : Link Recovery Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

@[expose] def store (s : Store Sparse Cell) (r : Store Recovery Cell) : Store Tape Cell
  | .inl i => r i
  | .inr (.inl (some w)) => s (.inl (.inl (.inr w)))
  | .inr (.inl none) => s (.inl (.inr ()))
  | .inr (.inr a) => s (.inr a)

@[expose] def recoveryInput (s : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (p : Store Pub Cell) (f : Store Itinerary Cell) :=
  ChronologicalRecoveryCm.recoveryInput (fun i => s (.inl i)) c p f

@[expose] def readySlot : Tape := .inr (.inr .ready)
def replySlot : Tape := .inl (port SolverItineraryJoinCm.sparseAnswer)
def statusSlot : Tape := .inl (port SolverItineraryJoinCm.sparseStatus)
@[expose] def publicSlot (i : Compact.Stack) : Tape := .inl (.inl i)

def eligible (v : View Tape Cell) :=
  (v readySlot == some (.bit true)) && (v statusSlot == some (.bit true))

@[expose] def ready (s : Store Sparse Cell) : Prop := (s (.inr .ready)).head? = some (.bit true)
def solved (s : Store Sparse Cell) : Prop := (s CompletedChronologicalSparseCm.status).head? = some (.bit true)

def emptyReturn : Block Recovery := (status false).seq returnFactor

private def active := recoveryLink.drawSub (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block)
private def empty := (recoveryLink.subcall emptyReturn).draw
def dispatch := Draw.Block.choose eligible active empty

def block := (sparseLink.drawSub CompletedChronologicalSparseCm.block).seq dispatch

@[expose] def sparseBase (s : Store Sparse Cell) : Store RationalFromSolvedCm.Base Cell :=
  fun i => s (.inl (.inl (.inl i)))

@[expose] def signedInput (N : ℕ) (s : Store Sparse Cell) (before : Store SolverSignedJoinCm.SignedTape Cell) : Store Pub Cell :=
  ReachedRationalPortCm.staged
    (SolverSignedJoinCm.bank (sparseBase s) (SelectedItineraryRootsCm.blankReply before)) (Compact.bin N)

@[expose] def signedOutput {N : ℕ} (s : Store Sparse Cell) (after : Store SolverSignedJoinCm.SignedTape Cell)
    (y : Outcome N (ZMod N)) (tick : ℕ) : Store Pub Cell :=
  ReachedRationalPortCm.published (SolverSignedJoinCm.bank (sparseBase s) after) (ReachedRationalPortCm.output y tick)

theorem input_reply (s : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (p : Store Pub Cell) (f : Store Itinerary Cell) :
    store s (recoveryInput s c p f) replySlot = s CompletedChronologicalSparseCm.answer := by rfl

theorem input_status (s : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (p : Store Pub Cell) (f : Store Itinerary Cell) :
    store s (recoveryInput s c p f) statusSlot = s CompletedChronologicalSparseCm.status := by rfl

private theorem signed_state (N : ℕ) (s : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (before : Store SolverSignedJoinCm.SignedTape Cell) (f : Store Itinerary Cell) :
    recoveryInput s c (signedInput N s before) f =
      ReachedRecoverStageCm.bank c (signedInput N s before) f := by
  funext i
  rcases i with (i|((i|_)|_))
  · rfl
  · cases i <;> rfl
  · rfl
  · rfl

private theorem signed_source (N : ℕ) (s t : Store Sparse Cell) (c : Store Compact.Stack Cell)
    (before : Store SolverSignedJoinCm.SignedTape Cell) (f : Store Itinerary Cell) :
    recoveryInput s c (signedInput N t before) f =
      recoveryInput s c (signedInput N s before) f := by
  funext i
  rcases i with (i|((i|_)|_))
  · rfl
  · cases i <;> rfl
  · rfl
  · rfl

private theorem sparse_exec {s t : Store Sparse Cell} {coins : List Bool} {work : ℕ}
    (run : CompletedChronologicalSparseCm.block.Exec s t coins work)
    (c : Store Compact.Stack Cell) (p : Store Pub Cell) (f : Store Itinerary Cell) :
    (sparseLink.drawSub CompletedChronologicalSparseCm.block).Exec
      (store s (recoveryInput s c p f)) (store t (recoveryInput t c p f)) coins work := by
  apply sparseLink.drawRun run
  · rintro (((_|_)|_)|_) <;> rfl
  · rintro (((_|_)|_)|_) <;> rfl
  · rintro ((_ | (((_ | _) | _) | _)) | ((_ | _) | _)) e <;> first | rfl | cases e

private theorem enter {t : Store Sparse Cell} {c : Store Compact.Stack Cell}
    {p : Store Pub Cell} {f : Store Itinerary Cell} {r : Store Recovery Cell}
    {fee : ℕ} (quota : ready t) (passed : solved t)
    (recover : (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
      (recoveryInput t c p f) r [] fee) :
    dispatch.Exec (store t (recoveryInput t c p f)) (store t r) [] (fee+2) := by
  have check : eligible (peek (store t (recoveryInput t c p f))) = true := by
    change (((t (.inr .ready)).head? == some (.bit true)) &&
      ((t CompletedChronologicalSparseCm.status).head? == some (.bit true))) = true
    rw [show (t (.inr .ready)).head? = some (.bit true) from quota,
      show (t CompletedChronologicalSparseCm.status).head? = some (.bit true) from passed]
    rfl
  have mounted := recoveryLink.drawRun recover
    (m := store t (recoveryInput t c p f)) (s := store t r)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|((_ | _)|_)) e <;> first | rfl | cases e)
  exact Draw.Block.choose_yes (cond := eligible) (D := empty) check mounted

@[expose] def emptyPrice (N : ℕ) (c : ReachedRecoverStageCm.Scratch) :=
  1 + 1 + CompactFactorReturnCm.price N c.index c.limit c.clock none

private theorem empty_exec (N : ℕ) (c : ReachedRecoverStageCm.Scratch) (p : Store Pub Cell)
    (f : Store Itinerary Cell) (noFactor : f factorPort = []) (noStatus : f statusPort = []) :
    emptyReturn.Exec (ReachedRecoverStageCm.bank (ReachedRecoverStageCm.initial N c) p f)
      (ReachedRecoverStageCm.done N none p (ReachedRecoverStageCm.staged f [] [.bit false]))
      (emptyPrice N c) := by
  exact (pushStatus (ReachedRecoverStageCm.initial N c) p f [] false noStatus noFactor).seq
    (returned N c p (ReachedRecoverStageCm.staged f [] [.bit false]) none rfl rfl)

/-- Publish the canonical empty result when the completed quota or the
validated sparse status fails. The rational or field jobs do not run. -/
theorem bypass {s t : Store Sparse Cell} {coins : List Bool} {work : ℕ}
    (run : CompletedChronologicalSparseCm.block.Exec s t coins work)
    (off : ¬ ready t ∨ ¬ solved t) (N : ℕ) (c : ReachedRecoverStageCm.Scratch)
    (p : Store Pub Cell) (f : Store Itinerary Cell) (noFactor : f factorPort = []) (noStatus : f statusPort = []) :
    let final := store t (ReachedRecoverStageCm.done N none
      (fun i => recoveryInput t (ReachedRecoverStageCm.initial N c) p f (.inr (.inl i)))
      (ReachedRecoverStageCm.staged f [] [.bit false]))
    block.Exec (store s (recoveryInput s (ReachedRecoverStageCm.initial N c) p f)) final coins
      (work+1+(emptyPrice N c+2)) ∧
      ∀ i, final (publicSlot i) = Compact.output N none i := by
  intro final
  let initial := ReachedRecoverStageCm.initial N c
  let current := recoveryInput t initial p f
  let published : Store Pub Cell := fun i => current (.inr (.inl i))
  have shape : current = ReachedRecoverStageCm.bank initial published f := by
    funext i
    rcases i with (_|(_|_)) <;> rfl
  have stopped : eligible (peek (store t current)) = false := by
    change (((t (.inr .ready)).head? == some (.bit true)) &&
      ((t CompletedChronologicalSparseCm.status).head? == some (.bit true))) = false
    cases off with
    | inl failed =>
      rw [beq_eq_false_iff_ne.mpr failed]
      rfl
    | inr failed =>
      rw [beq_eq_false_iff_ne.mpr failed, Bool.and_false]
  have stop := empty_exec N c published f noFactor noStatus
  rw [← shape] at stop
  have mounted := recoveryLink.subrun stop (m := store t current) (s := final)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|((_ | _)|_)) e <;> first | rfl | cases e)
  have skip := Draw.Block.choose_no (P := active) (cond := eligible) stopped mounted.draw
  refine ⟨?_, fun i => rfl⟩
  simpa only [block, dispatch, empty, List.append_nil] using (sparse_exec run initial p f).seq skip

/-- Join the reached signed and field receipts to the completed sparse
run. The composite consumes exactly the sparse run's random bits. -/
theorem reached {N : ℕ} {s t : Store Sparse Cell} {coins : List Bool} {work : ℕ}
    (run : CompletedChronologicalSparseCm.block.Exec s t coins work)
    (quota : ready t) (passed : solved t) (c : ReachedRecoverStageCm.Scratch)
    {before after : Store SolverSignedJoinCm.SignedTape Cell} {signedWork : ℕ}
    (same : before (.inl (some .answer)) = t CompletedChronologicalSparseCm.answer)
    (evaluated : ReachedSignedEvaluatorCm.block.Exec before after signedWork)
    (positive : 0 < N) (y : Outcome N (ZMod N)) (tick : ℕ)
    (tree : ∀ i, after (.inr (.inl i)) = TreeIO.state (ReachedRationalPortCm.report y tick) true i)
    (f : Store Itinerary Cell) (result : Option ℕ) (pFinal : Store Pub Cell) (fFinal : Store Itinerary Cell)
    {fieldWork : ℕ}
    (recovered : ReachedRecoverStageCm.block.Exec
      (ReachedRecoverStageCm.bank (ReachedRecoverStageCm.initial N c) (signedOutput t after y tick) f)
      (ReachedRecoverStageCm.done N result pFinal fFinal) fieldWork) :
    let final := store t (ReachedRecoverStageCm.done N result pFinal fFinal)
    ∃ fee, block.Exec
      (store s (recoveryInput s (ReachedRecoverStageCm.initial N c) (signedInput N s before) f))
      final coins (work+1+fee) ∧
      ∀ i, final (publicSlot i) = Compact.output N result i := by
  intro final
  obtain ⟨publicWork, produced⟩ := RationalFromSolvedCm.ofReply (sparseBase t) passed same evaluated
    positive y tick tree
  have recovered := ReachedRecoverStageCm.afterRational_exec produced recovered
  change (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
    (ReachedRecoverStageCm.bank (ReachedRecoverStageCm.initial N c) (signedInput N t before) f) _ [] _ at recovered
  rw [← signed_state] at recovered
  have complete := enter quota passed recovered
  refine ⟨publicWork+1+fieldWork+2, ?_, fun i => rfl⟩
  simpa only [block, List.append_nil, signed_source N s t] using
    (sparse_exec run (ReachedRecoverStageCm.initial N c) (signedInput N t before) f).seq complete

/-- A reached rational row lends its resident value and the original
validated answer to the selected field jobs. The compact result and
its proper-divisor condition come from the actual field return. -/
theorem row_exec {N : ℕ} [NeZero N] {s t : Store Sparse Cell} {coins : List Bool} {work : ℕ}
    (run : CompletedChronologicalSparseCm.block.Exec s t coins work)
    (quota : ready t) (passed : solved t) (c : ReachedRecoverStageCm.Scratch)
    {before after : Store SolverSignedJoinCm.SignedTape Cell} {signedWork : ℕ}
    (w budget : ℕ) {rs : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (replyEq : t CompletedChronologicalSparseCm.answer = Validate.binary w reply)
    (same : before (.inl (some .answer)) = Validate.binary w reply)
    (evaluated : ReachedSignedEvaluatorCm.block.Exec before after signedWork)
    (big : 1 < N) (a r : ZMod N) (tick : ℕ)
    (tree : ∀ i, after (.inr (.inl i)) = TreeIO.state (ReachedRationalPortCm.report (.row a) tick) true i)
    (jobs : List (AlignedItineraryCm.Job N rs reply)) :
    let field := ReachedRecoverStageCm.parked (ReachedRecoverStageCm.fieldInput w jobs r a)
    let outcome := MultiFieldFoldCm.outcome budget (jobs.reverse.map AlignedItineraryCm.Job.packet) a
    let result := MultiFieldFactorCm.result budget r outcome
    ∃ final fee, block.Exec
      (store s (recoveryInput s (ReachedRecoverStageCm.initial N c) (signedInput N s before) field))
      final coins (work+1+fee) ∧
      (∀ i, final (publicSlot i) = Compact.output N result i) ∧
      final replySlot = t CompletedChronologicalSparseCm.answer ∧
      final statusSlot = t CompletedChronologicalSparseCm.status ∧
      (∀ d, result = some d → BitXHeap.Safe N d) := by
  intro field outcome result
  let p := signedOutput t after (.row a) tick
  have answer : p replyPort = Validate.binary w reply := replyEq
  have rational : p ReachedRationalPortCm.numberSlot = Pick.Scalar.num N.size a.val := rfl
  have tag : p ReachedRationalPortCm.tagSlot = Compact.bin 1 :=
    ReachedRationalPortCm.published_tag (SolverSignedJoinCm.bank (sparseBase t) after) (.row a) tick
  obtain ⟨carry, recovered, safe⟩ := ReachedRecoverStageCm.row_exec w budget jobs r a big c p
    answer rational tag
  obtain ⟨fee, complete, portEq⟩ := reached run quota passed c (same.trans replyEq.symm)
    evaluated (by omega) (.row a) tick tree field result _ _ recovered
  exact ⟨_, fee, complete, portEq, rfl, rfl, safe⟩

end CompletedChronologicalRecoveryCm

#print axioms CompletedChronologicalRecoveryCm.bypass
#print axioms CompletedChronologicalRecoveryCm.reached
#print axioms CompletedChronologicalRecoveryCm.row_exec
