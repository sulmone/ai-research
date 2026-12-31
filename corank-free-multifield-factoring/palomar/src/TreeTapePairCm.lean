/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePackWire
import all BitTapePackWire

public section

/-! Pair two physical serialized trees by the tree codec's leading
pair bit and the exact concatenation of the children. -/
namespace TreeTapePairCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)

private def pairBit (_ : View Once.Port Cell) : Once.Port → Cmd Cell
  | .out => .push (.bit false)
  | .x => .stay

def block := Wire.Cat.block.seq (Order.Control.one pairBit)

@[expose] def fee (a : T) := 2*width a+2+1+1

theorem exec (a b : T) :
    block.Exec (Once.bank (tape a) (tape b)) (Once.bank [] (tape (.pair a b))) (fee a) := by
  have cat := Wire.Cat.exec (tape a) (tape b)
  have pair : (Order.Control.one pairBit).Exec (Once.bank [] (tape a++tape b))
      (Once.bank [] (tape (.pair a b))) 1 := by
    apply Order.Control.exec
    intro i
    cases i <;> simp [pairBit, Once.bank, Cmd.act, tape, TreeIO.word, bits]
  simpa only [TreeIO.tape_len, block, fee] using cat.seq pair

end TreeTapePairCm

#print axioms TreeTapePairCm.exec
