module

public import ReachedRationalPortCm
public import CompactFactorReturnCm
import all AlignedItineraryCm
import all CompactFactorReturnCm

public section

/-! Route the reached public rational result. An ordinary row lends its
actual residue tape to the ordered itinerary. A factor or exhausted
result skips the itinerary. All paths use the canonical compact return. -/
noncomputable section
namespace ReachedRecoverStageCm

open BitTape BitTape.PreHit.Main
open MainInternalChildLoop (Outcome)
open BitTape.Pick.Scalar (num)

set_option maxRecDepth 33000
set_option maxHeartbeats 6400000
set_option synthInstance.maxSize 4096

abbrev Pub := ReachedRationalPortCm.PublishedTape
abbrev Itinerary := AlignedItineraryCm.RecoveryTape
abbrev Tape := Compact.Stack ⊕ (Pub ⊕ Itinerary)

private def resident : Itinerary := .inl (.inr true)
@[expose] def product : Itinerary := .inr (.inl (.inr true))
@[expose] def replyPort : Pub := .inl (.inl SolverItineraryJoinCm.sparseAnswer)
@[expose] def rationalPort : Pub := ReachedRationalPortCm.numberSlot
@[expose] def factorPort : Itinerary := .inr MultiFieldFactorCm.factorSlot
def statusPort : Itinerary := .inr (.inr .status)

@[expose] def bank (c : Store Compact.Stack Cell) (p : Store Pub Cell) (f : Store Itinerary Cell) : Store Tape Cell
  | .inl i => c i
  | .inr (.inl i) => p i
  | .inr (.inr i) => f i

private def useItinerary : Link Itinerary Tape where
  toSlot i := if i = resident then some (.inr (.inl replyPort)) else
    if i = product then some (.inr (.inl rationalPort)) else some (.inr (.inr i))
  fromSlot
    | .inr (.inl i) => if i = replyPort then some resident else if i = rationalPort then some product else none
    | .inr (.inr i) => if i = resident ∨ i = product then none else some i
    | _ => none
  forward := by
    intro i x h
    by_cases a : i = resident
    · subst i; simp at h; subst x; rfl
    · by_cases b : i = product
      · subst i; simp [a] at h; subst x; rfl
      · simp [a,b] at h; subst x; simp [a,b]
  backward := by
    rintro (_ | (x | x)) i h
    · cases h
    · change (if x = replyPort then some resident else if x = rationalPort then some product else none) = some i at h
      by_cases a : x = replyPort
      · subst x; simp at h; subst i; rfl
      · by_cases b : x = rationalPort
        · subst x; simp [a] at h; subst i; rfl
        · simp [a,b] at h
    · change (if x = resident ∨ x = product then none else some x) = some i at h
      by_cases a : x = resident <;> by_cases b : x = product <;> simp [a,b] at h
      subst i
      simp [a,b]

private def useReturn : Link CompactFactorReturnCm.Tape Tape where
  toSlot | .inl i => some (.inl i) | .inr i => some (.inr (.inr (.inr i)))
  fromSlot | .inl i => some (.inl i) | .inr (.inr (.inr i)) => some (.inr i) | _ => none
  forward := by
    rintro (_|_) i h <;> cases h
    all_goals rfl
  backward := by
    rintro (_|(_|(_|_))) i h <;> cases h
    all_goals rfl

private def isRow (v : View Tape Cell) := v (.inr (.inl ReachedRationalPortCm.tagSlot)) == some (.bit true)
private def isFactor (v : View Tape Cell) := v (.inr (.inl ReachedRationalPortCm.tagSlot)) == some (.bit false)
private def moveEarly := Block.move (I := Tape) (.inr (.inl rationalPort)) (.inr (.inr factorPort)) (by decide)
private def status (hit : Bool) := Order.Control.one (fun (_ : View Tape Cell) i =>
  if i = .inr (.inr statusPort) then .push (.bit hit) else .stay)
private def early := moveEarly.seq (status true)
private def otherwise := Rational.Branch.choose isFactor early (status false)
private def fields := useItinerary.subcall AlignedItineraryCm.recover
private def dispatch := Rational.Branch.choose isRow fields otherwise
private def returnFactor := useReturn.subcall CompactFactorReturnCm.block

def block : Block Tape := dispatch.seq returnFactor

structure Scratch where
  index : List Cell
  limit : List Cell
  clock : List Cell

@[expose] def initial (N : ℕ) (c : Scratch) := Compact.setup (Compact.bin N) c.index c.limit c.clock [] []

@[expose] def parked (f : Store Itinerary Cell) : Store Itinerary Cell
  | .inl (.inr true) | .inr (.inl (.inr true)) => []
  | i => f i

@[expose] def replace (p : Store Pub Cell) (x : List Cell) : Store Pub Cell := fun i => if i = rationalPort then x else p i

@[expose] def finished (f : Store Itinerary Cell) : Store Itinerary Cell
  | .inl i => f (.inl i)
  | .inr i => CompactFactorReturnCm.drained (fun j => f (.inr j)) i

def staged (f : Store Itinerary Cell) (value flag : List Cell) : Store Itinerary Cell
  | .inr (.inr .factor) => value
  | .inr (.inr .status) => flag
  | i => f i

@[expose] def done (N : ℕ) (result : Option ℕ) (p : Store Pub Cell) (f : Store Itinerary Cell) : Store Tape Cell :=
  bank (Compact.output N result) p (finished f)


theorem done_public (N : ℕ) (result : Option ℕ) (p : Store Pub Cell) (f : Store Itinerary Cell)
    (i : Compact.Stack) : done N result p f (.inl i) = Compact.output N result i := by rfl

private theorem returned (N : ℕ) (c : Scratch) (p : Store Pub Cell) (f : Store Itinerary Cell)
    (result : Option ℕ)
    (d : f factorPort = Arena.payload N.size result) (a : f statusPort = [.bit result.isSome]) :
    returnFactor.Exec (bank (initial N c) p f) (done N result p f)
      (CompactFactorReturnCm.price N c.index c.limit c.clock result) := by
  apply useReturn.subrun (CompactFactorReturnCm.of_output N c.index c.limit c.clock result (fun i => f (.inr i)) d a)
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> rfl
  · rintro (_|(_|(_|_))) h <;> first | rfl | cases h

private theorem tested (c : Store Compact.Stack Cell) (p : Store Pub Cell) (f : Store Itinerary Cell) (code : ℕ)
    (tag : p ReachedRationalPortCm.tagSlot = Compact.bin code) :
    (isRow (peek (bank c p f)) = ((Compact.bin code).head? == some (.bit true))) ∧
      (isFactor (peek (bank c p f)) = ((Compact.bin code).head? == some (.bit false))) := by
  simp [isRow, isFactor, peek, bank, tag]

variable {N : ℕ} [NeZero N]

@[expose] def fieldInput {rs : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (w : ℕ) (jobs : List (AlignedItineraryCm.Job N rs reply)) (r a : ZMod N) : Store Itinerary Cell :=
  AlignedItineraryCm.sharedBank (AlignedItineraryCm.start w reply (AlignedItineraryCm.jobs jobs) [])
    (MultiFieldFactorCm.bank (MultiFieldFoldCm.start [] a) (num N.size r.val) [] [])

@[expose] def fieldOutput (A w : ℕ) (reply : Pick.Answer) (r carry : ZMod N) (y : Outcome N (ZMod N)) : Store Itinerary Cell :=
  AlignedItineraryCm.sharedBank (AlignedItineraryCm.start w reply [] []) (MultiFieldFactorCm.output A r carry y)

/-- Use the actual row residue as the ordered accumulator. The saved
validated sparse reply is shared with every field selector. -/
theorem row_exec {rs : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (w A : ℕ) (jobs : List (AlignedItineraryCm.Job N rs reply)) (r a : ZMod N) (big : 1 < N)
    (c : Scratch) (p : Store Pub Cell)
    (readyReply : p replyPort = Validate.binary w reply)
    (readyValue : p rationalPort = num N.size a.val)
    (tag : p ReachedRationalPortCm.tagSlot = Compact.bin 1) :
    let ps := jobs.reverse.map AlignedItineraryCm.Job.packet
    let y := MultiFieldFoldCm.outcome A ps a
    let result := MultiFieldFactorCm.result A r y
    ∃ carry,
      block.Exec (bank (initial N c) p (parked (fieldInput w jobs r a)))
        (done N result (replace p (fieldOutput A w reply r carry y product)) (parked (fieldOutput A w reply r carry y)))
        ((AlignedItineraryCm.price w jobs + 1 + (MultiFieldFoldCm.bill A ps + 1 +
          MultiFieldFactorCm.finishCost r y)) + 2 + 1 + CompactFactorReturnCm.price N c.index c.limit c.clock result) ∧
      ∀ d, result = some d → BitXHeap.Safe N d := by
  intro ps y result
  obtain ⟨carry, run⟩ := AlignedItineraryCm.recover_exec jobs w A r a big
  let before := fieldInput w jobs r a
  let after := fieldOutput A w reply r carry y
  let p' := replace p (after product)
  let stage := bank (initial N c) p (parked before)
  let tail := bank (initial N c) p' (parked after)
  have ready : AlignedItineraryCm.recover.Exec before after _ := run
  have mounted := useItinerary.subrun ready (m := stage) (s := tail)
    (by
      intro i
      by_cases same : i = resident
      · subst i; exact readyReply.symm
      · by_cases value : i = product
        · subst i; exact readyValue.symm
        · simp only [useItinerary, Link.get, ite_eq_right same, ite_eq_right value, stage, bank]
          rcases i with (i|(_|_))|((i|(_|_))|i) <;> first | rfl | exact (same rfl).elim | exact (value rfl).elim)
    (by
      intro i
      by_cases same : i = resident
      · subst i
        change Validate.binary w reply = replace p (after product) replyPort
        simpa [replace, replyPort, rationalPort, ReachedRationalPortCm.numberSlot] using readyReply.symm
      · by_cases value : i = product
        · subst i
          change after product = replace p (after product) rationalPort
          simp [replace]
        · simp only [useItinerary, Link.get, ite_eq_right same, ite_eq_right value, tail, bank]
          rcases i with (i|(_|_))|((i|(_|_))|i) <;> first | rfl | exact (same rfl).elim | exact (value rfl).elim)
    (by
      rintro (i|(i|i)) h
      · rfl
      · by_cases same : i = rationalPort
        · subst i; cases h
        · simp [stage,tail,bank,p',replace,same]
      · change (if i = resident ∨ i = product then none else some i) = none at h
        by_cases a : i = resident
        · subst i; rfl
        · by_cases b : i = product
          · subst i; rfl
          · simp [a,b] at h)
  have go : isRow (peek stage) = true := (tested (initial N c) p (parked before) 1 tag).1
  have step := Rational.Branch.choose_yes (D := otherwise) (cond := isRow) go mounted
  have data : (parked after) factorPort = Arena.payload N.size result := CompactFactorReturnCm.payload_eq N.size result
  have flag : (parked after) statusPort = [.bit result.isSome] := rfl
  exact ⟨carry, step.seq (returned N c p' (parked after) result data flag),
    fun d h => MultiFieldFactorCm.safe A r y d h⟩


private theorem pushStatus (c : Store Compact.Stack Cell) (p : Store Pub Cell) (f : Store Itinerary Cell)
    (d : List Cell) (b : Bool) (blank : f statusPort = []) (same : f factorPort = d) :
    (status b).Exec (bank c p f) (bank c p (staged f d [.bit b])) 1 := by
  apply Order.Control.exec
  rintro (i|(i|i))
  · rfl
  · rfl
  · rcases i with i|(_|i)
    · rfl
    · rfl
    · cases i with
      | rational => rfl
      | factor => exact same
      | status =>
        change Cell.bit b :: f statusPort = [Cell.bit b]
        rw [blank]

omit [NeZero N] in
/-- Transmit a proper factor already reached by the signed evaluator.
No field data is consumed on this branch. -/
theorem factor_exec (c : Scratch) (p : Store Pub Cell) (f : Store Itinerary Cell)
    (d : ℕ) (safe : BitXHeap.Safe N d)
    (tag : p ReachedRationalPortCm.tagSlot = Compact.bin 2)
    (readyValue : p rationalPort = num N.size d)
    (blankFactor : f factorPort = []) (blankStatus : f statusPort = []) :
    block.Exec (bank (initial N c) p f)
      (done N (some d) (replace p []) (staged f (num N.size d) [.bit true]))
      (4*N.size+7+1+1+2+2+1+CompactFactorReturnCm.price N c.index c.limit c.clock (some d)) ∧
      BitXHeap.Safe N d := by
  let start := bank (initial N c) p f
  let p' := replace p []
  let after := staged f (num N.size d) []
  let ready := staged f (num N.size d) [.bit true]
  have move := Block.move_exec (m := start) (s := bank (initial N c) p' after)
    (.inr (.inl rationalPort)) (.inr (.inr factorPort)) (by decide) (a := num N.size d)
    readyValue blankFactor (by simp [p',bank,replace]) rfl (by
      rintro (i|(i|i)) src dst
      · rfl
      · have off : i ≠ rationalPort := by intro eq; subst i; exact src rfl
        simp [start,p',bank,replace,off]
      · rcases i with i|(_|i)
        · rfl
        · rfl
        · cases i <;> first | rfl | exact (dst rfl).elim | exact blankStatus)
  rw [Mod.Update.num_length] at move
  have flag := pushStatus (initial N c) p' after (num N.size d) true rfl rfl
  have same : staged after (num N.size d) [.bit true] = ready := by
    funext i
    rcases i with i|(_|i)
    · rfl
    · rfl
    · cases i <;> rfl
  rw [same] at flag
  have checked := tested (initial N c) p f 2 tag
  have take : isFactor (peek start) = true := checked.2
  have skip : isRow (peek start) = false := checked.1
  have proceed := Rational.Branch.choose_no (P := fields) (cond := isRow) skip
    (Rational.Branch.choose_yes (D := status false) (cond := isFactor) take (move.seq flag))
  have payload : ready factorPort = Arena.payload N.size (some d) := CompactFactorReturnCm.payload_eq N.size (some d)
  exact ⟨proceed.seq (returned N c p' ready (some d) payload rfl),safe⟩

omit [NeZero N] in
/-- A rejected rational evaluation clears the compact work tapes and
publishes the empty outcome without touching the selected field list. -/
theorem exhausted_exec (c : Scratch) (p : Store Pub Cell) (f : Store Itinerary Cell)
    (tag : p ReachedRationalPortCm.tagSlot = Compact.bin 0)
    (blankFactor : f factorPort = []) (blankStatus : f statusPort = []) :
    block.Exec (bank (initial N c) p f) (done N none p (staged f [] [.bit false]))
      (1+2+2+1+CompactFactorReturnCm.price N c.index c.limit c.clock none) := by
  let start := bank (initial N c) p f
  have checked := tested (initial N c) p f 0 tag
  have noFactor : isFactor (peek start) = false := checked.2
  have noRow : isRow (peek start) = false := checked.1
  have step := Rational.Branch.choose_no (P := fields) (cond := isRow) noRow
    (Rational.Branch.choose_no (P := early) (cond := isFactor) noFactor
      (pushStatus (initial N c) p f [] false blankStatus blankFactor))
  exact step.seq (returned N c p (staged f [] [.bit false]) none rfl rfl)


private def publicProducerLink : Link Pub Tape where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

/-- Compose the actual signed-public producer with deterministic
recovery on the same physical tapes. This consumes no extra draws. -/
def afterRational (producer : Draw.Block Pub) : Draw.Block Tape :=
  (publicProducerLink.drawSub producer).seq block.draw

theorem afterRational_exec {producer : Draw.Block Pub} {p ready : Store Pub Cell}
    {c : Store Compact.Stack Cell} {f : Store Itinerary Cell} {out : Store Tape Cell}
    {coins : List Bool} {work recovery : ℕ}
    (publicRun : producer.Exec p ready coins work)
    (recoverRun : block.Exec (bank c ready f) out recovery) :
    (afterRational producer).Exec (bank c p f) out coins (work+1+recovery) := by
  have first := publicProducerLink.drawRun publicRun (m := bank c p f) (s := bank c ready f)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  simpa only [afterRational, List.append_nil] using first.seq recoverRun.draw

end ReachedRecoverStageCm

#print axioms ReachedRecoverStageCm.row_exec

#print axioms ReachedRecoverStageCm.factor_exec
#print axioms ReachedRecoverStageCm.exhausted_exec

#print axioms ReachedRecoverStageCm.afterRational_exec
