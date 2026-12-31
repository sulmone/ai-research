module

public import MultiFieldFactorCm
public import BitTapeCompact
import all BitTapeCompact

public section

/-! Transfer the terminal factor and status to the compact public ports.
The modulus tape survives, and the schedule and clock tapes are cleared. -/
namespace CompactFactorReturnCm

open BitTape
open MainInternalChildLoop (Outcome)
open BitTape.Pick.Scalar (num)

abbrev Tape := Compact.Stack ⊕ MultiFieldFactorCm.Tape

@[expose] def bank (publicTapes : Store Compact.Stack Cell) (field : Store MultiFieldFactorCm.Tape Cell) : Store Tape Cell :=
  Sum.elim publicTapes field

private def factor := (Sum.inr MultiFieldFactorCm.factorSlot : Tape)
private def status := (Sum.inr (.inr .status) : Tape)

private def moveFactor := Block.move factor (.inl .d) (by decide)
private def moveStatus := Block.move status (.inl .flag) (by decide)

@[expose] def cleanup : Block Compact.Stack := ((Block.clear .j).seq (Block.clear .f)).seq (Block.clear .clock)

private def publicLink : Link Compact.Stack Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def block : Block Tape := (moveFactor.seq moveStatus).seq (publicLink.subcall cleanup)

def drained (m : Store MultiFieldFactorCm.Tape Cell) : Store MultiFieldFactorCm.Tape Cell
  | .inr .factor | .inr .status => []
  | i => m i

private def factorMoved (m : Store MultiFieldFactorCm.Tape Cell) : Store MultiFieldFactorCm.Tape Cell
  | .inr .factor => []
  | i => m i

theorem payload_eq (w : ℕ) (result : Option ℕ) :
    ((result.map (num w)).getD []) = Arena.payload w result := by
  cases result with
  | none => rfl
  | some d =>
    change num w d = bits (BitXHeap.encode w d)
    rw [num, Mod.Update.low_eq]

private theorem cleanup_exec (N : ℕ) (j f c : List Cell) (result : Option ℕ) :
    cleanup.Exec (Compact.setup (Compact.bin N) j f c (Arena.payload N.size result) [.bit result.isSome])
      (Compact.output N result) (j.length+f.length+c.length+8) := by
  let d := Arena.payload N.size result
  let a := [Cell.bit result.isSome]
  have x := Block.clear_exec (m := Compact.setup (Compact.bin N) j f c d a)
    (s := Compact.setup (Compact.bin N) [] f c d a) Compact.Stack.j (a := j) rfl rfl
    (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have y := Block.clear_exec (m := Compact.setup (Compact.bin N) [] f c d a)
    (s := Compact.setup (Compact.bin N) [] [] c d a) Compact.Stack.f (a := f) rfl rfl
    (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  have z := Block.clear_exec (m := Compact.setup (Compact.bin N) [] [] c d a)
    (s := Compact.output N result) Compact.Stack.clock (a := c) rfl rfl
    (by intro i h; cases i <;> first | rfl | exact (h rfl).elim)
  exact ((x.seq y).seq z).mono (by omega)

@[expose] def source (N : ℕ) (j f c : List Cell) (m : Store MultiFieldFactorCm.Tape Cell) : Store Tape Cell :=
  bank (Compact.setup (Compact.bin N) j f c [] []) m

def target (N : ℕ) (result : Option ℕ) (m : Store MultiFieldFactorCm.Tape Cell) : Store Tape Cell :=
  bank (Compact.output N result) (drained m)

@[expose] def price (N : ℕ) (j f c : List Cell) (result : Option ℕ) :=
  4*(Arena.payload N.size result).length+7+1+(4+7)+1+(j.length+f.length+c.length+8)

/-- Publish the actual terminal factor and status as the canonical
compact result. The source factor and status are consumed. -/
theorem of_output (N : ℕ) (j f c : List Cell) (result : Option ℕ)
    (m : Store MultiFieldFactorCm.Tape Cell)
    (factorPayload : m MultiFieldFactorCm.factorSlot = Arena.payload N.size result)
    (statusPayload : m (.inr .status) = [.bit result.isSome]) :
    block.Exec (source N j f c m) (target N result m) (price N j f c result) := by
  let d := Arena.payload N.size result
  let a := [Cell.bit result.isSome]
  let first := bank (Compact.setup (Compact.bin N) j f c d []) (factorMoved m)
  let ready := bank (Compact.setup (Compact.bin N) j f c d a) (drained m)
  have copyFactor := Block.move_exec (m := source N j f c m) (s := first)
    factor (.inl .d) (by decide) (a := d) factorPayload rfl rfl rfl (by
      rintro (i|i) h g
      · cases i <;> first | rfl | exact (g rfl).elim
      · rcases i with i|i
        · rfl
        · cases i <;> first | rfl | exact (h rfl).elim)
  have copyStatus := Block.move_exec (m := first) (s := ready)
    status (.inl .flag) (by decide) (a := a) statusPayload rfl rfl rfl (by
      rintro (i|i) h g
      · cases i <;> first | rfl | exact (g rfl).elim
      · rcases i with i|i
        · rfl
        · cases i <;> first | rfl | exact (h rfl).elim)
  have finish := publicLink.subrun (cleanup_exec N j f c result) (m := ready) (s := target N result m)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  exact (copyFactor.seq copyStatus).seq finish

variable {N : ℕ} [NeZero N]

/-- Specialize to the actual ordered reconstruction output. The exported
result retains its proper-divisor proof. -/
theorem exec (A : ℕ) (rational carry : ZMod N) (y : Outcome N (ZMod N)) (j f c : List Cell) :
    let result := MultiFieldFactorCm.result A rational y
    let m := MultiFieldFactorCm.output A rational carry y
    block.Exec (source N j f c m) (target N result m) (price N j f c result) ∧
      ∀ d, result = some d → BitXHeap.Safe N d := by
  intro result m
  refine ⟨of_output N j f c result m ?_ rfl, fun d good => MultiFieldFactorCm.safe A rational y d good⟩
  exact payload_eq N.size result

end CompactFactorReturnCm

#print axioms CompactFactorReturnCm.payload_eq
#print axioms CompactFactorReturnCm.of_output
#print axioms CompactFactorReturnCm.exec
