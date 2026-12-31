/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericCm

public section

/-! Produce the chronological collector's fixed modulus and ten-window
tapes directly from the original binary input. -/
noncomputable section
namespace PrivateStationPortsCm

open BitTape BitXCode BitYCost

private def write (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x (.literal .nil))

private def windows : T := .fst (.app (.literal TenScreenNumericCm.code) T.env.fst)

def code : T := .mk (write T.env.fst) (write windows)

def block := Pair.block code

@[expose] def visits (N : ℕ) :=
  40 * TreeIO.width (num N) + 40 * TreeIO.width (TenScreenNumericCm.schedule N) +
    TenScreenNumericCm.valuePrice N + 40

theorem counted (N : ℕ) :
    Within code (BitXCursor.Heap.inputCode N 0 [])
      (.pair (num (TreeIO.token (num N))) (num (TreeIO.token (TenScreenNumericCm.schedule N)))) (visits N) := by
  let e := BitXCursor.Heap.inputCode N 0 []
  have n : Within T.env.fst e (num N) 2 := Within.env.left
  have w := ((TenScreenNumericCm.call N).run Within.literal n).left
  have numBits := TreeIO.writes (num N) [] .nil
  have winBits := TreeIO.writes (TenScreenNumericCm.schedule N) [] .nil
  rw [List.append_nil] at numBits winBits
  have encoded := (Within.app Within.literal (n.mk Within.literal) numBits).mk
    (Within.app Within.literal (w.mk Within.literal) winBits)
  rw [← TreeIO.number, ← TreeIO.number] at encoded
  exact encoded.mono (by unfold visits; omega)

theorem exec (N : ℕ) :
    ∃ work, block.Exec (Pair.input N 0)
      (Pair.setup (Compact.bin N) [] (TreeIO.tape (num N)) (TreeIO.tape (TenScreenNumericCm.schedule N))) work := by
  have ready := Pair.exec (counted N)
  rw [Pair.output, TreeIO.bin_token, TreeIO.bin_token] at ready
  exact ⟨_, ready⟩

end PrivateStationPortsCm

#print axioms PrivateStationPortsCm.exec
