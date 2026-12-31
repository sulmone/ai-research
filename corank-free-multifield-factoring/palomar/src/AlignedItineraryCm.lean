module

public import AlignedFieldPacketCm
public import MultiFieldFactorCm
public import BitTapePreHitMainLoader
import all BitTapePreHitMainLoader
import all LedgerSelectedRowsCm

public section

/-! Traverse a serialized list of aligned field views. Each lap copies
the resident validated reply, selects one view, and prepends one field
packet to the shared itinerary. No field count is fixed in the machine. -/
namespace AlignedItineraryCm

open BitTape BitTape.Order BitTape.PreHit.Main
open BitTape.Order.Stream (word words)
open MultiFieldAlignmentCm (coefficientRows)

structure Job (N : ℕ) (rows : List MultiFieldAlignmentCm.Row) (reply : Pick.Answer) where
  field : ℕ
  packet : MultiFieldFoldCm.Packet N
  coefficients : ((Pick.chosen rows (reply.getD [])).map (fun row => row.coefficients field)).flatMap id =
    words packet.factors

@[expose] def Job.view {N rows reply} (j : Job N rows reply) := coefficientRows rows j.field

@[expose] def Job.data {N rows reply} (j : Job N rows reply) := LedgerSelectedRowsCm.source j.view

def Job.line {N rows reply} (j : Job N rows reply) : List Cell :=
  j.data.reverse ++ .sep :: (j.packet.prefix ++ [.mark])

abbrev Tape := AlignedFieldPacketCm.Tape ⊕ Bool

@[expose] def jobsSlot : Tape := .inr false
@[expose] def itinerarySlot : Tape := .inl (.inr .itinerary)
private def residentSlot : Tape := .inr true
private def dataSlot : Tape := .inl (.inl (some .data))
private def currentReply : Tape := .inl (.inl (some .answer))
private def headerSlot : Tape := .inl (.inr .prefix)

def bank (jobs resident : List Cell) (work : Store AlignedFieldPacketCm.Tape Cell) : Store Tape Cell
  | .inl i => work i
  | .inr false => jobs
  | .inr true => resident

private def selection (ok : Bool) (data reply : List Cell) : Store (Option Pick.Stack) Cell
  | none => []
  | some i => Pick.bank data reply [.bit ok] [] [] i

private def state (jobs resident : List Cell) (ok : Bool) (data reply header itinerary : List Cell) : Store Tape Cell :=
  bank jobs resident (AlignedFieldPacketCm.bank (selection ok data reply) [] header itinerary)

def start (w : ℕ) (reply : Pick.Answer) (jobs itinerary : List Cell) : Store Tape Cell :=
  state jobs (Validate.binary w reply) reply.isSome [] [] [] itinerary

private def viewLink : Link Loader.Reg Tape where
  toSlot | .src => some jobsSlot | .rows => some dataSlot | _ => none
  fromSlot | .inr false => some .src | .inl (.inl (some .data)) => some .rows | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((_|j)|j)|(_|_)) i h
    · cases h
    · cases j <;> cases h
      rfl
    · cases h
    · cases h; rfl
    · cases h

private def loadView := viewLink.subcall (Loader.read .rows)

private def headerRule : Rule Tape Cell Bool
  | true, _ => (true, fun _ => .stay)
  | false, h =>
    match h jobsSlot with
    | none => (true, fun _ => .stay)
    | some c =>
      if c = .mark then (true, fun i => if i = jobsSlot then .pop else .stay)
      else (false, fun i => if i = jobsSlot then .pop else if i = headerSlot then .push c else .stay)

private theorem stopped : Stopped headerRule true := fun _ => rfl
private def loadHeader := (Sweep.identity Tape).call headerRule false true stopped

private def replay := Block.copy residentSlot currentReply (by decide)
private def mark := Order.Control.one (fun (_ : View Tape Cell) i =>
  if i = itinerarySlot then .push .mark else .stay)

private def packetLink : Link AlignedFieldPacketCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def emit := packetLink.subcall AlignedFieldPacketCm.block
private def clear := Block.clear dataSlot
private def step : Block Tape := ((((loadView.seq loadHeader).seq replay).seq mark).seq emit).seq clear

def block : Block Tape := step.loop jobsSlot

private theorem viewClean (rows : List (List Cell)) : Cell.sep ∉ LedgerSelectedRowsCm.source rows := by
  induction rows with
  | nil => simp [LedgerSelectedRowsCm.source, Pick.archive]
  | cons cs rows ih =>
    simp_all [LedgerSelectedRowsCm.source, Pick.archive, Pick.record, Pick.header, ScaleRun.maskRow, bits]

private theorem markFree (p : LiteralPublicOrder.Word) : Cell.mark ∉ word p := by
  induction p with
  | nil => simp [word]
  | cons a p ih => simp [Stream.word_cons, Stream.record, Stream.term_eq, bits, ih]

private theorem prefixClean {N : ℕ} (p : MultiFieldFoldCm.Packet N) : Cell.mark ∉ p.prefix := by
  simp [MultiFieldFoldCm.Packet.prefix, Params.piece, markFree, Height.nat, Evaluate.enc, Stream.term_eq, bits]

private theorem viewRun (data s resident : List Cell) (ok : Bool) (itinerary : List Cell)
    (clean : Cell.sep ∉ data) :
    loadView.Exec (state (data.reverse ++ .sep :: s) resident ok [] [] [] itinerary)
      (state s resident ok data [] [] itinerary) (data.length+1) := by
  have act := Loader.pop .rows (by decide)
    (Loader.bank (data.reverse ++ .sep :: s) [] [] [] [] [] [] [])
    (Loader.bank s [] data [] [] [] [] []) data s clean rfl rfl rfl rfl
    (by intro i h g; cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim)
  apply viewLink.subrun act
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (((_|i)|i)|(_|_)) h
    · rfl
    · cases i <;> first | rfl | cases h
    · cases i <;> rfl
    · cases h
    · rfl

private theorem headerChunk (xs s resident data acc itinerary : List Cell) (ok : Bool)
    (clean : Cell.mark ∉ xs) :
    Runs headerRule false (state (xs ++ .mark::s) resident ok data [] acc itinerary) true
      (state s resident ok data [] (xs.reverse++acc) itinerary) (xs.length+1) := by
  induction xs generalizing acc with
  | nil =>
    exact Runs.one rfl (by rintro (i|(_|_)) <;> rfl)
  | cons c xs ih =>
    have ne : c ≠ .mark := fun eq => clean (eq ▸ List.mem_cons_self)
    have tick : Runs headerRule false (state ((c::xs) ++ .mark::s) resident ok data [] acc itinerary) false
        (state (xs ++ .mark::s) resident ok data [] (c::acc) itinerary) 1 := by
      apply Runs.one
      · simp [headerRule, peek, jobsSlot, state, bank, ne]
      · rintro ((i|i)|(_|_))
        all_goals first | cases i <;> simp [headerRule, peek, jobsSlot, headerSlot, state, bank, ne, Cmd.act] |
          simp [headerRule, peek, jobsSlot, headerSlot, state, bank, ne, Cmd.act]
        all_goals rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (tick.trans (ih _ (fun z => clean (List.mem_cons_of_mem _ z)))).mono (by omega)

private theorem headerRun (xs s resident data itinerary : List Cell) (ok : Bool) (clean : Cell.mark ∉ xs) :
    loadHeader.Exec (state (xs ++ .mark::s) resident ok data [] [] itinerary)
      (state s resident ok data [] xs.reverse itinerary) (xs.length+1) := by
  have h := headerChunk xs s resident data [] itinerary ok clean
  rw [List.append_nil] at h
  exact (Sweep.identity Tape).invoke stopped h (fun _ => rfl) (fun _ => rfl) (by intro i x; cases x)

@[expose] def Job.fee {N rows reply} (j : Job N rows reply) (w : ℕ) : ℕ :=
  let records := (LedgerSelectedRowsCm.chosen j.view reply).map fun cs => (0, cs)
  (j.data.length+1)+1+(j.packet.prefix.length+1)+1+(3*(Validate.binary w reply).length+4)+1+1+1+
    (LedgerSelectedRowsCm.selectionPrice w j.view reply+1+MaterializedLedgerDecode.steps 0 records+
      1+((words j.packet.factors).length+1)+1+(j.packet.prefix.length+1))+1+(j.data.length+2)

private theorem stepRun {N rows reply} (j : Job N rows reply) (w : ℕ) (tail itinerary : List Cell) :
    step.Exec (start w reply (j.line ++ tail) itinerary)
      (start w reply tail (j.packet.entry ++ itinerary)) (j.fee w) := by
  let original := Validate.binary w reply
  let ok := reply.isSome
  have load := viewRun j.data (j.packet.prefix ++ .mark::tail) original ok itinerary (viewClean j.view)
  have eq : j.line ++ tail = j.data.reverse ++ .sep :: (j.packet.prefix ++ .mark::tail) := by
    simp [Job.line, List.append_assoc]
  rw [← eq] at load
  have header := headerRun j.packet.prefix tail original j.data itinerary ok (prefixClean j.packet)
  have copy := Block.copy_exec (m := state tail original ok j.data [] j.packet.prefix.reverse itinerary)
    (s := state tail original ok j.data original j.packet.prefix.reverse itinerary) residentSlot currentReply
    (by decide) (a := original) rfl rfl rfl (by
      rintro (((_|i)|i)|(_|_)) h <;> first | rfl | cases i <;> first | rfl | exact (h rfl).elim)
  have tick : mark.Exec (state tail original ok j.data original j.packet.prefix.reverse itinerary)
      (state tail original ok j.data original j.packet.prefix.reverse (.mark::itinerary)) 1 := by
    apply Order.Control.exec
    rintro ((i|i)|(_|_)) <;> first | rfl | cases i <;> rfl
  have make := packetLink.subrun (AlignedFieldPacketCm.exec w j.field rows reply j.packet itinerary j.coefficients)
    (m := state tail original ok j.data original j.packet.prefix.reverse (.mark::itinerary))
    (s := state tail original ok j.data [] [] (j.packet.entry ++ itinerary))
    (by rintro ((_|i)|i) <;> rfl)
    (by rintro ((_|i)|i) <;> rfl)
    (by rintro (i|(_|_)) h <;> first | rfl | cases h)
  have wipe := Block.clear_exec (m := state tail original ok j.data [] [] (j.packet.entry ++ itinerary))
    (s := start w reply tail (j.packet.entry ++ itinerary)) dataSlot (a := j.data) rfl rfl (by
      rintro (((_|i)|i)|(_|_)) h <;> first | rfl | cases i <;> first | rfl | exact (h rfl).elim)
  exact (((((load.seq header).seq copy).seq tick).seq make).seq wipe)

def jobs {N rows reply} (js : List (Job N rows reply)) := js.flatMap Job.line

@[expose] def itinerary {N rows reply} (js : List (Job N rows reply)) :=
  MultiFieldFoldCm.stream (js.reverse.map Job.packet)

@[expose] def price {N rows reply} (w : ℕ) (js : List (Job N rows reply)) :=
  (js.map (fun j => j.fee w+2)).sum+1

theorem exec {N rows reply} (js : List (Job N rows reply)) (w : ℕ) (tail : List Cell) :
    block.Exec (start w reply (jobs js) tail) (start w reply [] (itinerary js ++ tail)) (price w js) := by
  induction js generalizing tail with
  | nil => exact Block.exit step (i := jobsSlot) (m := start w reply [] tail) rfl
  | cons j js ih =>
    have tick := stepRun j w (jobs js) tail
    have nonempty : start w reply (j.line ++ jobs js) tail jobsSlot ≠ [] := by
      change (j.line ++ jobs js) ≠ []
      simp [Job.line]
    have done := ih (j.packet.entry ++ tail)
    have run := tick.iter nonempty done
    simpa [block, jobs, itinerary, MultiFieldFoldCm.stream, List.reverse_cons, List.append_assoc,
      price, Nat.add_assoc] using run

abbrev RecoveryTape := Tape ⊕ MultiFieldFactorCm.Tape

private def recoverySource : MultiFieldFactorCm.Tape := .inl (.inl .src)

private def assemblyLink : Link Tape RecoveryTape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def recoveryLink : Link MultiFieldFactorCm.Tape RecoveryTape where
  toSlot i := if i = recoverySource then some (.inl itinerarySlot) else some (.inr i)
  fromSlot
    | .inl i => if i = itinerarySlot then some recoverySource else none
    | .inr i => if i = recoverySource then none else some i
  forward := by
    intro i j h
    by_cases eq : i = recoverySource
    · subst i; cases h; rfl
    · rw [ite_eq_right eq] at h
      cases h
      exact ite_eq_right eq
  backward := by
    rintro (j|j) i h
    · change (if j = itinerarySlot then some recoverySource else none) = some i at h
      by_cases eq : j = itinerarySlot
      · subst j; cases h; rfl
      · simp [eq] at h
    · change (if j = recoverySource then none else some j) = some i at h
      by_cases eq : j = recoverySource
      · subst j; cases h
      · rw [ite_eq_right eq] at h
        cases h
        exact ite_eq_right eq

def sharedBank (assembly : Store Tape Cell) (recover : Store MultiFieldFactorCm.Tape Cell) :
    Store RecoveryTape Cell := Sum.elim assembly recover

def recover : Block RecoveryTape := (assemblyLink.subcall block).seq
  (recoveryLink.subcall MultiFieldFactorCm.block)

/-- The whole serialized view list feeds one physical recovery itinerary.
The same resident reply remains available after reconstruction. -/
theorem recover_exec {N rows reply} [NeZero N] (js : List (Job N rows reply)) (w A : ℕ)
    (r a : ZMod N) (big : 1 < N) :
    let ps := js.reverse.map Job.packet
    let y := MultiFieldFoldCm.outcome A ps a
    let staged := MultiFieldFactorCm.bank (MultiFieldFoldCm.start [] a) (BitTape.Pick.Scalar.num N.size r.val) [] []
    ∃ carry, recover.Exec (sharedBank (start w reply (jobs js) []) staged)
      (sharedBank (start w reply [] []) (MultiFieldFactorCm.output A r carry y))
      (price w js + 1 + (MultiFieldFoldCm.bill A ps + 1 + MultiFieldFactorCm.finishCost r y)) := by
  intro ps y staged
  let prepared := start w reply [] (itinerary js)
  have listRun := exec js w []
  rw [List.append_nil] at listRun
  have built := assemblyLink.subrun listRun
    (m := sharedBank (start w reply (jobs js) []) staged) (s := sharedBank prepared staged)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|i) h <;> first | rfl | cases h)
  obtain ⟨carry, folded⟩ := MultiFieldFactorCm.exec A ps r a big
  let result := MultiFieldFactorCm.output A r carry y
  have noSource : result recoverySource = [] := by
    change MultiFieldFactorCm.output A r carry y recoverySource = []
    cases y <;> rfl
  have computed := recoveryLink.subrun folded
    (m := sharedBank prepared staged) (s := sharedBank (start w reply [] []) result)
    (by rintro ((i|(_|_))|i) <;> first | rfl | cases i <;> rfl)
    (by
      intro i
      by_cases eq : i = recoverySource
      · subst i; exact noSource
      · simp [recoveryLink, Link.get, eq, sharedBank, result, y])
    (by
      rintro (i|i) h
      · change (if i = itinerarySlot then some recoverySource else none) = none at h
        rcases i with (i|i)|(_|_)
        · rfl
        · cases i <;> first | rfl | cases h
        · rfl
        · rfl
      · change (if i = recoverySource then none else some i) = none at h
        by_cases eq : i = recoverySource
        · subst i; exact noSource.symm
        · simp [eq] at h)
  exact ⟨carry, built.seq computed⟩

end AlignedItineraryCm

#print axioms AlignedItineraryCm.exec

#print axioms AlignedItineraryCm.recover_exec
