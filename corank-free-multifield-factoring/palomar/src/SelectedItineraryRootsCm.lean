module

public import SelectedRationalRootsCm
public import AlignedItineraryCm
public import SelectedDenominatorCm
import all LedgerSelectedRowsCm
import all SelectedDenominatorCm
import all AlignedItineraryCm

public section

/-! The reached signed rational value becomes the public starting
product. The reached private scalar value becomes the comparison root.
A public factor can leave directly on the common factor port. -/
namespace SelectedItineraryRootsCm

open BitTape BitTape.PreHit.Main
open MainInternalChildLoop (Outcome)
open LiteralPublicRational (Entry)
open FifthSignedSourceWord (RationalKey)
open BitTape.Pick.Scalar (num)
open SelectedRationalRootsCm (fee signedView scalarView selectedEntries selectedScalars publicOutcome privateRoot drained)

abbrev Public := SelectedRationalRootsCm.Tape Rational.Port
abbrev Private := SelectedRationalRootsCm.Tape Pick.Fold.Stack
abbrev Tape := (Public ⊕ Private) ⊕ AlignedItineraryCm.RecoveryTape

private def initialProduct : AlignedItineraryCm.RecoveryTape := .inr (.inl (.inr true))
private def comparisonRoot : AlignedItineraryCm.RecoveryTape := .inr (.inr .rational)
@[expose] def factorSlot : Tape := .inr (.inr (.inr .factor))

private def publicLink : Link Public Tape where
  toSlot
    | .inr .acc => some (.inr initialProduct)
    | .inr .factor => some factorSlot
    | i => some (.inl (.inl i))
  fromSlot
    | .inr (.inr (.inl (.inr true))) => some (.inr .acc)
    | .inr (.inr (.inr .factor)) => some (.inr .factor)
    | .inl (.inl (.inr .acc)) | .inl (.inl (.inr .factor)) => none
    | .inl (.inl i) => some i
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by
    rintro ((((j|j)|j))|(j|((j|(_|_))|j))) i h <;> try cases h
    all_goals first | rfl | cases j <;> cases h <;> rfl

private def privateLink : Link Private Tape where
  toSlot
    | .inr .acc => some (.inr comparisonRoot)
    | i => some (.inl (.inr i))
  fromSlot
    | .inr (.inr (.inr .rational)) => some (.inr .acc)
    | .inl (.inr (.inr .acc)) => none
    | .inl (.inr i) => some i
    | _ => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by
    rintro ((j|(j|j))|(j|(j|j))) i h <;> try cases h
    all_goals first | rfl | cases j <;> cases h <;> rfl

private def itineraryLink : Link AlignedItineraryCm.RecoveryTape Tape where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

@[expose] def bank (p : Store Public Cell) (s : Store Private Cell) (r : Store AlignedItineraryCm.RecoveryTape Cell) : Store Tape Cell
  | .inl (.inl i) => p i
  | .inl (.inr i) => s i
  | .inr i => r i

@[expose] def parkedPublic (p : Store Public Cell) : Store Public Cell
  | .inr .acc | .inr .factor => []
  | i => p i

@[expose] def parkedPrivate (s : Store Private Cell) : Store Private Cell
  | .inr .acc => []
  | i => s i

private def publicFold := publicLink.subcall SelectedRationalRootsCm.publicBlock
private def privateFold := privateLink.subcall SelectedRationalRootsCm.privateBlock
private def itinerary := itineraryLink.subcall AlignedItineraryCm.recover
private def havePublic (v : View Tape Cell) : Bool := (v (.inr initialProduct)).isSome
private def idle := Order.Control.one (I := Tape) (fun _ _ => .stay)
private def resume := Rational.Branch.choose havePublic (privateFold.seq itinerary) idle

def block : Block Tape := publicFold.seq resume

variable {N : ℕ} [NeZero N]

@[expose] def preparedPublic (r : RationalKey → ZMod N) (keyWidth exponentWidth w : ℕ)
    (rows : List (List Entry)) (reply : Pick.Answer) : Store Public Cell :=
  SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w (signedView r keyWidth exponentWidth rows) reply)
    (Rational.ready N [])

@[expose] def donePublic (r : RationalKey → ZMod N) (keyWidth exponentWidth _w : ℕ)
    (rows : List (List Entry)) (reply : Pick.Answer) (y : Outcome N (ZMod N)) : Store Public Cell :=
  parkedPublic (SelectedRationalRootsCm.bank
    (drained (LedgerSelectedRowsCm.output (signedView r keyWidth exponentWidth rows) reply)) (Rational.result y))

@[expose] def preparedPrivate (w : ℕ) (a : ZMod N) (rows : List (Option (ZMod N))) (reply : Pick.Answer) : Store Private Cell :=
  SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w (scalarView rows) reply)
    (Pick.Fold.bank (num N.size a.val) (num N.size N) [] [])

@[expose] def donePrivate (a : ZMod N) (rows : List (Option (ZMod N))) (reply : Pick.Answer) : Store Private Cell :=
  parkedPrivate (SelectedRationalRootsCm.bank (drained (LedgerSelectedRowsCm.output (scalarView rows) reply))
    (Pick.Fold.bank (num N.size a.val) (num N.size N) [] (num N.size (privateRoot a rows reply).val)))

@[expose] def preparedItinerary {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (w : ℕ) (jobs : List (AlignedItineraryCm.Job N rows reply)) (pub priv factor : List Cell) :
    Store AlignedItineraryCm.RecoveryTape Cell :=
  AlignedItineraryCm.sharedBank (AlignedItineraryCm.start w reply (AlignedItineraryCm.jobs jobs) [])
    (MultiFieldFactorCm.bank (Loader.pack (Loader.plain [] [] [] []) (num N.size N) pub) priv factor [])

@[expose] def publicFee (r : RationalKey → ZMod N) (keyWidth exponentWidth w : ℕ) (rows : List (List Entry))
    (reply : Pick.Answer) := fee w (signedView r keyWidth exponentWidth rows) reply
  (Rational.fee keyWidth exponentWidth N.size (selectedEntries rows reply).length)

omit [NeZero N] in
private theorem public_run {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (r : RationalKey → ZMod N)
    (big : 1 < N) (A kw dw w : ℕ) (signed : List (List Entry)) (p : Store Private Cell)
    (fit : Rational.Fit kw dw (selectedEntries signed reply)) :
    let y := publicOutcome A r signed reply
    publicFold.Exec (bank (preparedPublic r kw dw w signed reply) p (preparedItinerary w jobs [] [] []))
      (bank (donePublic r kw dw w signed reply y) p
        (preparedItinerary w jobs (Rational.result y .acc) [] (Rational.result y .factor)))
      (publicFee r kw dw w signed reply) := by
  intro y
  apply publicLink.subrun (SelectedRationalRootsCm.public_exec big A kw dw w r signed reply fit)
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (((i|i)|i)|(i|((i|(_|_))|i))) h
    · cases h
    · cases i <;> first | rfl | cases h
    · rfl
    · rfl
    · rfl
    · rfl
    · cases h
    · cases i <;> first | rfl | cases h

/-- A successful public rational fold feeds the field fold directly.
The selected private scalar product feeds the actual final GCD test. -/
theorem exec {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (r : RationalKey → ZMod N)
    (big : 1 < N) (A kw dw w : ℕ) (signed : List (List Entry)) (scalars : List (Option (ZMod N)))
    (base a : ZMod N) (fit : Rational.Fit kw dw (selectedEntries signed reply))
    (reached : publicOutcome A r signed reply = .row a) :
    let ps := jobs.reverse.map AlignedItineraryCm.Job.packet
    let y := MultiFieldFoldCm.outcome A ps a
    let z := privateRoot base scalars reply
    ∃ carry, block.Exec
      (bank (preparedPublic r kw dw w signed reply) (preparedPrivate w base scalars reply)
        (preparedItinerary w jobs [] [] []))
      (bank (donePublic r kw dw w signed reply (.row a)) (donePrivate base scalars reply)
        (AlignedItineraryCm.sharedBank (AlignedItineraryCm.start w reply [] [])
          (MultiFieldFactorCm.output A z carry y)))
      (publicFee r kw dw w signed reply + 1 + (
        fee w (scalarView scalars) reply (Pick.Fold.price N.size (selectedScalars scalars reply).length) + 1 +
        (AlignedItineraryCm.price w jobs + 1 + (MultiFieldFoldCm.bill A ps + 1 + MultiFieldFactorCm.finishCost z y)) + 2)) := by
  intro ps y z
  let p := preparedPrivate w base scalars reply
  let q := donePublic r kw dw w signed reply (.row a)
  have before := public_run jobs r big A kw dw w signed p fit
  dsimp only at before
  rw [reached] at before
  have scalarsRun := privateLink.subrun (SelectedRationalRootsCm.private_exec big w base scalars reply)
    (m := bank q p (preparedItinerary w jobs (num N.size a.val) [] []))
    (s := bank q (donePrivate base scalars reply) (preparedItinerary w jobs (num N.size a.val) (num N.size z.val) []))
    (by rintro (i|i) <;> cases i <;> rfl) (by rintro (i|i) <;> cases i <;> rfl)
    (by rintro ((i|(i|i))|(i|(i|i))) h <;> first | rfl | cases i <;> first | rfl | cases h)
  obtain ⟨carry, run⟩ := AlignedItineraryCm.recover_exec jobs w A z a big
  have terminal := itineraryLink.subrun run
    (m := bank q (donePrivate base scalars reply) (preparedItinerary w jobs (num N.size a.val) (num N.size z.val) []))
    (s := bank q (donePrivate base scalars reply) (AlignedItineraryCm.sharedBank (AlignedItineraryCm.start w reply [] [])
      (MultiFieldFactorCm.output A z carry y)))
    (by intro i; rfl) (by intro i; rfl) (by rintro ((i|i)|i) h <;> first | rfl | cases h)
  have hit : havePublic (peek (bank q p (preparedItinerary w jobs (num N.size a.val) [] []))) = true := by
    change (num N.size a.val).head?.isSome = true
    have nonempty : num N.size a.val ≠ [] := by
      intro empty
      have n := Nat.lt_size_self N
      have len := congrArg List.length empty
      rw [BitTape.Mod.Update.num_length, List.length_nil] at len
      rw [len, pow_zero] at n
      omega
    cases h : num N.size a.val <;> first | rfl | exact (nonempty h).elim
  have after := Rational.Branch.choose_yes (cond := havePublic) (D := idle) hit (scalarsRun.seq terminal)
  exact ⟨carry, before.seq after⟩


omit [NeZero N] in
/-- A failed rational fold or its checked early factor bypasses the
private fold and itinerary. The factor stays on the common factor tape. -/
theorem public_stop {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (r : RationalKey → ZMod N)
    (big : 1 < N) (A kw dw w : ℕ) (signed : List (List Entry)) (p : Store Private Cell)
    (fit : Rational.Fit kw dw (selectedEntries signed reply))
    (blocked : Rational.result (publicOutcome A r signed reply) .acc = []) :
    let y := publicOutcome A r signed reply
    block.Exec (bank (preparedPublic r kw dw w signed reply) p (preparedItinerary w jobs [] [] []))
      (bank (donePublic r kw dw w signed reply y) p
        (preparedItinerary w jobs (Rational.result y .acc) [] (Rational.result y .factor)))
      (publicFee r kw dw w signed reply + 4) := by
  intro y
  let s := bank (donePublic r kw dw w signed reply y) p
    (preparedItinerary w jobs (Rational.result y .acc) [] (Rational.result y .factor))
  have off : havePublic (peek s) = false := by
    change (Rational.result y .acc).head?.isSome = false
    rw [show Rational.result y .acc = [] from blocked]
    rfl
  have halt : idle.Exec s s 1 := Order.Control.exec _ _ _ (by intro i; rfl)
  have skip := Rational.Branch.choose_no (cond := havePublic) (P := privateFold.seq itinerary) off halt
  exact (public_run jobs r big A kw dw w signed p fit).seq skip

open Order.Stream (word)

@[expose] def jobStem {N rows reply} (j : AlignedItineraryCm.Job N rows reply) : List Cell :=
  j.data.reverse ++ [.sep] ++ (word j.packet.initial).reverse ++ [.sep] ++
    (Order.Height.nat N).reverse ++ [.sep] ++ (Order.Evaluate.enc j.packet.root).reverse ++ [.sep] ++
    (word j.packet.modulus).reverse ++ [.sep]

theorem line_with_denominator {N rows reply} (j : AlignedItineraryCm.Job N rows reply) (tail : List Cell) :
    j.line ++ tail = jobStem j ++ (word j.packet.denominator).reverse ++ .sep :: .mark :: tail := by
  simp only [AlignedItineraryCm.Job.line, MultiFieldFoldCm.Packet.prefix, Order.Params.piece,
    jobStem, List.append_assoc, List.cons_append, List.nil_append]

/-- The selected-atom denominator writer emits exactly one complete job
on the source format consumed by the physical field itinerary. -/
theorem denominator_job {N rows reply} (j : AlignedItineraryCm.Job N rows reply) (A w : ℕ) (leading : ℤ)
    (atomRows : List (List MainInternalRequestLoop.Atom)) (tail : List Cell)
    (den : j.packet.denominator = SelectedDenominatorCm.denominator A j.packet.modulus leading atomRows reply) :
    let denView := SelectedDenominatorCm.view j.packet.modulus leading atomRows
    let done := SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output denView reply)
    SelectedDenominatorCm.packet.Exec
      (SelectedDenominatorCm.bank (SelectedRationalRootsCm.bank (LedgerSelectedRowsCm.input w denView reply)
        (Order.Add.bank (word j.packet.initial) [] (word j.packet.modulus))) (jobStem j).reverse (.sep :: .mark :: tail))
      (SelectedDenominatorCm.bank (SelectedRationalRootsCm.bank done (Order.Add.bank [] [] (word j.packet.modulus)))
        [] (j.line ++ tail))
      (SelectedDenominatorCm.cost A w j.packet.modulus leading atomRows reply + 1 +
        ((word j.packet.denominator).length+1) + 1 + ((jobStem j).length+1)) := by
  intro denView done
  have reached := SelectedDenominatorCm.packet_exec A w j.packet.modulus leading atomRows reply
    j.packet.positive (jobStem j) (.mark :: tail)
  rw [line_with_denominator, den]
  exact reached

private def residentReply : Tape := .inr (.inl (.inr true))
private def publicReply : Tape := .inl (.inl (.inl (some .answer)))
private def privateReply : Tape := .inl (.inr (.inl (some .answer)))

@[expose] def blankReply {I : Type} (s : Store (SelectedRationalRootsCm.Tape I) Cell) :
    Store (SelectedRationalRootsCm.Tape I) Cell
  | .inl (some .answer) => []
  | i => s i

private def copyReplyLink (privateSide : Bool) : Link Pad.Stack Tape where
  toSlot
    | .src => some (if privateSide then privateReply else publicReply)
    | .skeleton => some residentReply
    | _ => none
  fromSlot
    | .inr (.inl (.inr true)) => some .skeleton
    | .inl (.inl (.inl (some .answer))) => if privateSide then none else some .src
    | .inl (.inr (.inl (some .answer))) => if privateSide then some .src else none
    | _ => none
  forward := by intro i j h; cases i <;> cases privateSide <;> cases h <;> rfl
  backward := by
    rintro ((((_|k)|j)|((_|k)|j))|((j|(_|_))|j)) i h
    · cases h
    · cases k <;> cases privateSide <;> cases h
      rfl
    · cases h
    · cases h
    · cases k <;> cases privateSide <;> cases h
      rfl
    · cases h
    · cases h
    · cases h
    · cases h; rfl
    · cases h

private def copyReply (privateSide : Bool) := (copyReplyLink privateSide).call Pad.rule .start .done Pad.stopped

def fromResident := ((copyReply false).seq (copyReply true)).seq block

/-- The two arithmetic selectors can share the same resident validated
reply as the field traversal. Only their working copies are consumed. -/
theorem resident_exec {p : Store Public Cell} {s : Store Private Cell}
    {it : Store AlignedItineraryCm.RecoveryTape Cell} {out : Store Tape Cell} {ticks : ℕ}
    (publicEq : p (.inl (some .answer)) = it (.inl (.inr true)))
    (privateEq : s (.inl (some .answer)) = it (.inl (.inr true)))
    (used : block.Exec (bank p s it) out ticks) :
    fromResident.Exec (bank (blankReply p) (blankReply s) it) out
      (6 * (it (.inl (.inr true))).length + 10 + ticks) := by
  let raw := it (.inl (.inr true))
  have copied := Pad.runs [] raw
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append] at copied
  have pub := (copyReplyLink false).invoke Pad.stopped copied
    (m := bank (blankReply p) (blankReply s) it) (s := bank p (blankReply s) it)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | exact publicEq.symm)
    (by
      rintro ((i|i)|i) h
      · rcases i with (_|i)|i
        · rfl
        · cases i <;> first | rfl | cases h
        · rfl
      · rfl
      · rfl)
  have priv := (copyReplyLink true).invoke Pad.stopped copied
    (m := bank p (blankReply s) it) (s := bank p s it)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | exact privateEq.symm)
    (by
      rintro ((i|i)|i) h
      · rfl
      · rcases i with (_|i)|i
        · rfl
        · cases i <;> first | rfl | cases h
        · rfl
      · rfl)
  exact ((pub.seq priv).seq used).mono (by dsimp only [raw]; omega)

end SelectedItineraryRootsCm

#print axioms SelectedItineraryRootsCm.exec

#print axioms SelectedItineraryRootsCm.public_stop
#print axioms SelectedItineraryRootsCm.denominator_job

#print axioms SelectedItineraryRootsCm.resident_exec
