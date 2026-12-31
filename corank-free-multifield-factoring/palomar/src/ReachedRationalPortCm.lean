module

public import BitTapeTreeStep
public import SolverSignedJoinCm
public import BitYReconstructRational
public import BitTapePrePad
public import BitTapeModUpdate
import all BitTapeTreeStep
import all BitYReconstructRational
import all BitTapePrePad
import all BitTapeModUpdate

public section

/-! Project the signed evaluator's reached outcome tree to a fixed-width
number and its physical failure, row or factor tag. -/
noncomputable section
namespace ReachedRationalPortCm

open BitTape BitXCode BitYCost BitYReconstruct
open MainInternalChildLoop (Outcome)

variable {N : ℕ}

@[expose] def value : Outcome N (ZMod N) → ℕ
  | .failed => 0
  | .row z => z.val
  | .factor d _ => d

@[expose] def tagNumber : Outcome N (ZMod N) → ℕ
  | .failed => 0
  | .row _ => 1
  | .factor _ _ => 2

@[expose] def report (y : Outcome N (ZMod N)) (tick : ℕ) : T :=
  runTree (outcomeTree (residue N)) (y,tick)

private def chooseTag : T :=
  let tag := T.arg.fst.fst
  let data := T.arg.fst.snd.fst
  .branch tag (.literal (.pair (num 0) (num 0)))
    (.branch tag.snd (.mk data (.literal (num 1))) (.mk data (.literal (num 2))))

private def projectCode : T :=
  .app (.lam chooseTag) (.fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env)))

private theorem projectTag (positive : 0 < N) (y : Outcome N (ZMod N)) (tick : ℕ) (ctx : T) :
    Within chooseTag (TreeIO.frame chooseTag (report y tick) ctx)
      (.pair (num (value y)) (num (tagNumber y))) 30 := by
  have read := Within.arg (x := report y tick) (f := .pair chooseTag ctx)
  cases y with
  | failed => exact (Within.no read.left.left Within.literal).mono (by decide)
  | row z =>
    have val : residue N z = num z.val := by cases N with | zero => omega | succ n => rfl
    have h : Within T.arg.fst.snd.fst (TreeIO.frame chooseTag (report (.row z) tick) ctx) (num z.val) 5 := by
      rw [← val]
      exact read.left.right.left
    exact (Within.yes read.left.left (Within.no read.left.left.right (h.mk Within.literal))).mono (by decide)
  | factor d safe =>
    exact (Within.yes read.left.left (Within.yes read.left.left.right
      (read.left.right.left.mk Within.literal))).mono (by decide)

private def ticks (x : T) := 40*TreeIO.width x+45

private theorem counted (positive : 0 < N) (y : Outcome N (ZMod N)) (tick : ℕ) :
    Within projectCode (BitXCursor.Heap.inputCode (TreeIO.token (report y tick)) 0 [])
      (.pair (num (value y)) (num (tagNumber y))) (ticks (report y tick)) := by
  let x := report y tick
  let env := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have input : Within (.fst .env) env (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at input
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have decoded := (Within.app Within.literal input read).left
  exact (Within.app Within.lam decoded (projectTag positive y tick env)).mono (by simp only [ticks, x]; omega)

abbrev Tape := Pair.Port ⊕ Unit

@[expose] def bank (p : Store Pair.Port Cell) (bound : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr _ => bound

private def pairLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def padLink : Link Bool Tape where
  toSlot | false => some (.inr ()) | true => some (.inl .first)
  fromSlot | .inr _ => some false | .inl .first => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (j|_) i h
    · cases j <;> cases h; rfl
    · cases h; rfl

def block := ((pairLink.subcall (Block.clear Pair.Port.second)).seq
  (pairLink.subcall (Pair.block projectCode))).seq (padLink.subcall PrePad.block)

@[expose] def input (y : Outcome N (ZMod N)) (tick : ℕ) :=
  bank (TreeIO.state (report y tick) true) (Compact.bin N)

@[expose] def output (y : Outcome N (ZMod N)) (tick : ℕ) :=
  bank (Pair.setup (TreeIO.tape (report y tick)) [] (Pick.Scalar.num N.size (value y))
    (Compact.bin (tagNumber y))) []

def price (y : Outcome N (ZMod N)) (tick : ℕ) :=
  let x := report y tick
  let token := TreeIO.token x
  3+1+Pair.cost token 0 (BitZGate.fuel projectCode token 0 (ticks x)) (value y) (tagNumber y)+1+(5*N.size+10)

/-- The physical tagged output supplies a modulus-width rational value
in the ordinary branch and a proper divisor in the factor branch. -/
theorem exec (positive : 0 < N) (y : Outcome N (ZMod N)) (tick : ℕ) :
    block.Exec (input y tick) (output y tick) (price y tick) := by
  let x := report y tick
  let encoded := TreeIO.tape x
  let fresh := Pair.setup encoded [] [] []
  let projected := Pair.setup encoded [] (Compact.bin (value y)) (Compact.bin (tagNumber y))
  have dropped : (Block.clear Pair.Port.second).Exec (TreeIO.state x true) fresh 3 :=
    Block.clear_exec Pair.Port.second (a := [.bit true]) rfl rfl
      (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have clear := pairLink.subrun dropped (m := input y tick) (s := bank fresh (Compact.bin N))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) h
      · cases h
      · cases i; rfl)
  have decoded := Pair.exec (counted positive y tick)
  rw [Pair.input,Pair.output,TreeIO.bin_token] at decoded
  have read := pairLink.subrun decoded
    (m := bank fresh (Compact.bin N)) (s := bank projected (Compact.bin N))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) h
      · cases h
      · cases i; rfl)
  have fit : value y < N := by
    let _ : NeZero N := ⟨positive.ne'⟩
    cases y with
    | failed => exact positive
    | row z => exact ZMod.val_lt z
    | factor d safe => exact safe.2.1
  have padded := padLink.subrun (PrePad.exec fit)
    (m := bank projected (Compact.bin N)) (s := output y tick)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | simp [output, bank, Link.get, padLink, Pick.Scalar.num, Mod.Update.low_eq, PrePad.bank, Pair.setup])
    (by
      rintro (i|_) h
      · cases i <;> first | rfl | cases h
      · cases h)
  exact (clear.seq read).seq padded


abbrev PublishedTape := SolverSignedJoinCm.Tape ⊕ Unit

@[expose] def published (s : Store SolverSignedJoinCm.Tape Cell) (out : Store Tape Cell) : Store PublishedTape Cell
  | .inl (.inr (.inr (.inl i))) => out (.inl i)
  | .inr () => out (.inr ())
  | .inl i => s i

@[expose] def staged (s : Store SolverSignedJoinCm.Tape Cell) (bound : List Cell) : Store PublishedTape Cell
  | .inl i => s i
  | .inr () => bound


@[expose] def numberSlot : PublishedTape := .inl (.inr (.inr (.inl .first)))
@[expose] def tagSlot : PublishedTape := .inl (.inr (.inr (.inl .second)))

theorem published_number (s : Store SolverSignedJoinCm.Tape Cell) (y : Outcome N (ZMod N)) (tick : ℕ) :
    published s (output y tick) numberSlot = Pick.Scalar.num N.size (value y) := by rfl

theorem published_tag (s : Store SolverSignedJoinCm.Tape Cell) (y : Outcome N (ZMod N)) (tick : ℕ) :
    published s (output y tick) tagSlot = Compact.bin (tagNumber y) := by rfl

private def signedLink : Link SolverSignedJoinCm.Tape PublishedTape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def portLink : Link Tape PublishedTape where
  toSlot | .inl i => some (.inl (.inr (.inr (.inl i)))) | .inr () => some (.inr ())
  fromSlot | .inl (.inr (.inr (.inl i))) => some (.inl i) | .inr () => some (.inr ()) | _ => none
  forward := by rintro (_|_) j h <;> cases h <;> rfl
  backward := by rintro ((_ | (_ | (_ | _))) | _) i h <;> cases h <;> rfl

private def publish := (portLink.subcall block).draw
private def wait := (Order.Control.one (fun (_ : View PublishedTape Cell) _ => .stay)).draw
private def passed (v : View PublishedTape Cell) : Bool := v (.inl (.inl SolverItineraryJoinCm.sparseStatus)) == some (.bit true)
private def select := Draw.Block.choose passed publish wait

def join (solver : Draw.Block ArchivePrefixSolveCm.Tape) :=
  (signedLink.drawSub (SolverSignedJoinCm.block solver)).seq select

/-- Decode the actual reached signed tree in place after the sparse and
signed evaluator. The sparse reply and status remain available. -/
theorem joined_exec {solver : Draw.Block ArchivePrefixSolveCm.Tape}
    {start after : Store SolverSignedJoinCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (run : (SolverSignedJoinCm.block solver).Exec start after coins work)
    (pass : (after (.inl SolverItineraryJoinCm.sparseStatus)).head? = some (.bit true))
    (positive : 0 < N) (y : Outcome N (ZMod N)) (tick : ℕ)
    (tree : ∀ i, after (.inr (.inr (.inl i))) = TreeIO.state (report y tick) true i) :
    (join solver).Exec (staged start (Compact.bin N)) (published after (output y tick)) coins
      (work+1+(price y tick+2)) := by
  have first := signedLink.drawRun run
    (m := staged start (Compact.bin N)) (s := staged after (Compact.bin N))
    (by intro i; rfl) (by intro i; rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have next := portLink.subrun (exec positive y tick)
    (m := staged after (Compact.bin N)) (s := published after (output y tick))
    (by
      rintro (i|u)
      · exact (tree i).symm
      · cases u
        rfl)
    (by rintro (i|_) <;> rfl)
    (by rintro ((_ | (_ | (_ | _))) | _) h <;> first | rfl | cases h)
  have yes : passed (peek (staged after (Compact.bin N))) = true := by
    change ((after (.inl SolverItineraryJoinCm.sparseStatus)).head? == some (.bit true)) = true
    rw [pass]
    rfl
  have found := Draw.Block.choose_yes (D := wait) (cond := passed) yes next.draw
  simpa only [join, select, publish, List.append_nil] using first.seq found

end ReachedRationalPortCm

#print axioms ReachedRationalPortCm.exec

#print axioms ReachedRationalPortCm.joined_exec
