/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeTreeStep
import all BitTapeTreeStep

@[expose] public section

/-! Convert a numbered tree field to the compact binary tape the
sparse dimension initializer reads. Preserve the original tree. -/
namespace TreeNumericPortCm

open BitTape BitXCode BitYCost

def read (headField : Bool) : T := if headField then .fst .arg else .arg

def code (headField : Bool) : T :=
  .app (.lam (.mk (read headField) (.literal (num 0))))
    (.fst (.app (.literal (.pair TreeIO.parse .nil)) (.fst .env)))

def block (headField : Bool) := Pair.block (code headField)

def visits (x : T) := 40 * TreeIO.width x + 30

theorem counted (headField : Bool) (x : T) (n : ℕ)
    (shape : if headField then ∃ tail, x = .pair (num n) tail else x = num n) :
    Within (code headField) (BitXCursor.Heap.inputCode (TreeIO.token x) 0 [])
      (.pair (num n) (num 0)) (visits x) := by
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have input : Within (.fst .env) e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at input
  have parsed := TreeIO.reads x [] .nil
  rw [List.append_nil] at parsed
  have value := (Within.app Within.literal input parsed).left
  let p := T.mk (read headField) (.literal (num 0))
  have out : Within (read headField) (TreeIO.frame p x e) (num n) 3 := by
    cases headField with
    | false =>
      change x = num n at shape
      exact shape ▸ (Within.arg.mono (by decide))
    | true =>
      change ∃ tail, x = .pair (num n) tail at shape
      obtain ⟨tail, rfl⟩ := shape
      exact Within.arg.left
  exact (Within.app Within.lam value (out.mk Within.literal)).mono (by unfold visits; omega)

theorem exec (headField : Bool) (x : T) (n : ℕ)
    (shape : if headField then ∃ tail, x = .pair (num n) tail else x = num n) :
    (block headField).Exec (Pair.setup (TreeIO.tape x) [] [] [])
      (Pair.setup (TreeIO.tape x) [] (Compact.bin n) [])
      (Pair.cost (TreeIO.token x) 0 (BitZGate.fuel (code headField) (TreeIO.token x) 0 (visits x)) n 0) := by
  have h := Pair.exec (counted headField x n shape)
  rw [Pair.input, Pair.output, TreeIO.bin_token] at h
  exact h

end TreeNumericPortCm

#print axioms TreeNumericPortCm.exec
