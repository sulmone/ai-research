module

public import ScheduledPrivateClassGuardCm
public import CompactFactorReturnCm
public import BitTapePrePad
import all BitTapePrePad
import all CompactFactorReturnCm
import all ScheduledPrivateFactorCm

public section

/-! Publish the divisor read from the actual Brown early reply. The
original compact modulus sets the width and stays on its input tape. -/
noncomputable section
namespace ScheduledPrivateDivisorReturnCm

open BitTape BitXCode BitYCost
open KalaiClassLaw (Reduced)
open KalaiCompositeRow RamifiedTranslation
open BitTape.Private.Capture.Slot (discovered)

set_option maxRecDepth 29000
set_option maxHeartbeats 600000

abbrev Port := Compact.Stack ⊕ Pair.Port

private def pairLink : Link Pair.Port Port where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def padLink : Link Bool Port where
  toSlot | false => some (.inr .arg) | true => some (.inr .first)
  fromSlot | .inr .arg => some false | .inr .first => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|j) i h
    · cases h
    · cases j <;> cases h <;> rfl

private def useReturn : Link CompactFactorReturnCm.Tape Port where
  toSlot
    | .inl i => some (.inl i)
    | .inr (.inr .factor) => some (.inr .first)
    | .inr (.inr .status) => some (.inr .second)
    | _ => none
  fromSlot
    | .inl i => some (.inl i)
    | .inr .first => some (.inr (.inr .factor))
    | .inr .second => some (.inr (.inr .status))
    | _ => none
  forward := by
    rintro (_|(_|j)) i h
    · cases h; rfl
    · cases h
    · cases j <;> cases h <;> rfl
  backward := by
    rintro (_|j) i h
    · cases h; rfl
    · cases j <;> cases h <;> rfl

private def project : T := .mk T.arg.snd.fst (.literal (num 1))

private def code : T :=
  .app (.lam project) (.fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env)))

private def readsCost (found : T) := 40 * TreeIO.width found + 30

private theorem reads (old : T) (d : ℕ) :
    Within code (BitXCursor.Heap.inputCode (TreeIO.token (discovered old d)) 0 [])
      (.pair (num d) (num 1)) (readsCost (discovered old d)) := by
  let found := discovered old d
  let env := BitXCursor.Heap.inputCode (TreeIO.token found) 0 []
  have input : Within (.fst .env) env (num (TreeIO.token found)) 2 := Within.env.left
  rw [TreeIO.number] at input
  have read := TreeIO.reads found [] .nil
  rw [List.append_nil] at read
  have decoded := (Within.app Within.literal input read).left
  have value : Within T.arg.snd.fst (TreeIO.frame project found env) (num d) 4 := Within.arg.right.left
  have tagged : Within project (TreeIO.frame project found env) (.pair (num d) (num 1)) 6 :=
    value.mk Within.literal
  exact (Within.app Within.lam decoded tagged).mono (by simp only [readsCost, found]; omega)

private def projectDivisor := pairLink.subcall (Pair.block code)

private def copyModulus := Block.copy (Sum.inl Compact.Stack.x : Port) (.inr .arg) (by decide)

private def padDivisor := padLink.subcall PrePad.block

private def portBlock := ((projectDivisor.seq copyModulus).seq padDivisor).seq
  (useReturn.subcall CompactFactorReturnCm.block)

def price (N : ℕ) (j f c : List Cell) (old : T) (d : ℕ) :=
  let found := discovered old d
  let token := TreeIO.token found
  Pair.cost token 0 (BitZGate.fuel code token 0 (readsCost found)) d 1
    + 1 + (3*N.size+4) + 1 + (5*N.size+10)
    + 1 + CompactFactorReturnCm.price N j f c (some d)

private theorem port_exec (N d : ℕ) (j f c : List Cell) (old : T) (fit : d < N) :
    portBlock.Exec
      (Sum.elim (Compact.setup (Compact.bin N) j f c [] []) (TreeIO.state (discovered old d) false))
      (Sum.elim (Compact.output N (some d)) (TreeIO.state (discovered old d) false))
      (price N j f c old d) := by
  let found := discovered old d
  let enc := TreeIO.tape found
  let p := Compact.setup (Compact.bin N) j f c [] []
  let input := Sum.elim p (TreeIO.state found false)
  let extracted := Sum.elim p (Pair.setup enc [] (Compact.bin d) [.bit true])
  let bound := Sum.elim p (Pair.setup enc (Compact.bin N) (Compact.bin d) [.bit true])
  let payload := Arena.payload N.size (some d)
  let padded := Sum.elim p (Pair.setup enc [] payload [.bit true])
  have pull := Pair.exec (reads old d)
  rw [Pair.input, Pair.output, TreeIO.bin_token] at pull
  have projected := pairLink.subrun pull (m := input) (s := extracted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_|_) h <;> first | rfl | cases h)
  have save := Block.copy_exec (m := extracted) (s := bound) (Sum.inl Compact.Stack.x : Port)
    (.inr .arg) (by decide) (a := Compact.bin N) rfl rfl rfl (by
      rintro (_|i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim)
  rw [Compact.bin_len] at save
  have ready := padLink.subrun (PrePad.exec fit) (m := bound) (s := padded)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_|i) h; rfl; cases i <;> first | rfl | cases h)
  let field : Store MultiFieldFactorCm.Tape Cell := MultiFieldFactorCm.bank (fun _ => []) [] payload [.bit true]
  have out := useReturn.subrun (CompactFactorReturnCm.of_output N j f c (some d) field rfl rfl)
    (m := padded) (s := Sum.elim (Compact.output N (some d)) (TreeIO.state found false))
    (by rintro (_|(_|i)); rfl; rfl; cases i <;> rfl)
    (by rintro (_|(_|i)); rfl; rfl; cases i <;> rfl)
    (by rintro (_|i) h; cases h; cases i <;> first | rfl | cases h)
  exact ((projected.seq save).seq ready).seq out

abbrev Tape := Compact.Stack ⊕ ScheduledPrivateTraceCm.Tape

@[expose] def bank (c : Store Compact.Stack Cell) (s : Store ScheduledPrivateTraceCm.Tape Cell) : Store Tape Cell :=
  Sum.elim c s

private def mounted : Link Port Tape where
  toSlot
    | .inl i => some (.inl i)
    | .inr i => some (.inr (.inl (.inl (.inl (.inl i)))))
  fromSlot
    | .inl i => some (.inl i)
    | .inr (.inl (.inl (.inl (.inl i)))) => some (.inr i)
    | _ => none
  forward := by rintro (_|_) i h <;> cases h <;> rfl
  backward := by rintro (_|((((_|_)|_)|_)|_)) i h <;> cases h <;> rfl

def block := mounted.subcall portBlock

/-- On a reached Brown divisor station, the actual result publishes as
Compact.output, with the entire private bank preserved. -/
theorem exec (N d : ℕ) (j f c : List Cell) (old : T) (fit : d < N)
    (rows : List TenScreenPrivateParityCm.Row) (rest fixedN : List Cell) :
    let station := ScheduledPrivateTraceCm.bank
      (ScheduledPrivateFactorCm.foundStation N (discovered old d) rows) rest fixedN
    block.Exec (bank (Compact.setup (Compact.bin N) j f c [] []) station)
      (bank (Compact.output N (some d)) station) (price N j f c old d) := by
  intro station
  apply mounted.subrun (port_exec N d j f c old fit)
  · rintro (i|p)
    · rfl
    · cases p <;> rfl
  · rintro (i|p)
    · rfl
    · cases p <;> rfl
  · rintro (_|_) h
    · cases h
    · rfl

theorem safe_exec {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (I J : Reduced (u*v)) (unit : IsUnit ((canonical (classEquiv I)).norm : A u v))
    (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d)
    (j f c : List Cell) (old : T) (rows : List TenScreenPrivateParityCm.Row)
    (rest fixedN : List Cell) :
    let station := ScheduledPrivateTraceCm.bank
      (ScheduledPrivateFactorCm.foundStation (u*v) (discovered old d) rows) rest fixedN
    block.Exec (bank (Compact.setup (Compact.bin (u*v)) j f c [] []) station)
      (bank (Compact.output (u*v) (some d)) station) (price (u*v) j f c old d) ∧
      BitXHeap.Safe (u*v) d := by
  have safe : BitXHeap.Safe (u*v) d := (ScheduledPrivateClassGuardCm.early_factor_proper I J unit d hit).1
  exact ⟨exec (u*v) d j f c old safe.2.1 rows rest fixedN, safe⟩

end ScheduledPrivateDivisorReturnCm

#print axioms ScheduledPrivateDivisorReturnCm.exec
#print axioms ScheduledPrivateDivisorReturnCm.safe_exec
