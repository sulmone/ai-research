/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivatePlanInputCm

public section

/-! Derive the class precision from the actual array horizon in the
decoded plan. The same numeric query feeds frame generation. -/
noncomputable section
namespace NumericPrivatePlanInputCm

open BitTape BitXCode BitYCost
open PrivateArrayQuotaMountCm (Query raw)
open PrivatePlanInputCm (caps context saved)

set_option maxRecDepth 26000
set_option maxHeartbeats 5600000

private def write (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x (.literal .nil))

private def quota := T.pair (BitYSeed.body PrivateArrayQuotaMountCm.fast) .nil

private def body : T :=
  let n := T.arg.fst
  let rates := T.arg.snd.snd.snd.fst
  let input := T.mk n rates
  let horizon := (T.app (.literal quota) input).fst
  let ctx := T.mk (T.mk (.literal .nil) (T.mk horizon (.literal .nil))) (.literal .nil)
  let shared := T.mk (T.mk horizon n) (T.mk ctx (.literal (BitTape.Private.Capture.config caps)))
  .mk (write shared) (write input)

private def decodePlan : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) T.env.fst)

def code : T := .app (.lam body) decodePlan

def block := Pair.block code

@[expose] def request (q : Query) := PrivateSharedBootCm.input q.N (raw q) (context (raw q)) caps

@[expose] def visits (q : Query) (knobs probe rest : T) :=
  2*((PrivateArrayQuotaMountCm.room q + 2)^BitYSeed.exp PrivateArrayQuotaMountCm.fast) +
    40 * (TreeIO.width (saved q knobs probe rest) + TreeIO.width (request q) +
      TreeIO.width (PrivateArrayQuotaMountCm.input q)) + 200

theorem counted (q : Query) (knobs probe rest : T) :
    let x := saved q knobs probe rest
    Within code (BitXCursor.Heap.inputCode (TreeIO.token x) 0 [])
      (.pair (num (TreeIO.token (request q))) (num (TreeIO.token (PrivateArrayQuotaMountCm.input q))))
      (visits q knobs probe rest) := by
  intro x
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) 0 []
  have n : Within T.env.fst e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at n
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have decoded := (Within.app Within.literal n read).left
  let ctx := TreeIO.frame body x e
  have v : Within .arg ctx x 2 := Within.arg
  have input := v.left.mk v.right.right.right.left
  have a := BitYSeed.priced PrivateArrayQuotaMountCm.fast q quota
  have value := (Within.app Within.literal input a).left
  have home := ((Within.literal (y := T.nil)).mk (value.mk (Within.literal (y := T.nil)))).mk
    (Within.literal (y := T.nil))
  have shared := (value.mk v.left).mk (home.mk (Within.literal (y := BitTape.Private.Capture.config caps)))
  have sharedTape := TreeIO.writes (request q) [] .nil
  have inputTape := TreeIO.writes (PrivateArrayQuotaMountCm.input q) [] .nil
  rw [List.append_nil] at sharedTape inputTape
  have result := (Within.app Within.literal (shared.mk Within.literal) sharedTape).mk
    (Within.app Within.literal (input.mk Within.literal) inputTape)
  rw [← TreeIO.number, ← TreeIO.number] at result
  exact (Within.app Within.lam decoded result).mono (by
    unfold visits
    have same : TreeIO.width x = TreeIO.width (saved q knobs probe rest) := rfl
    omega)

theorem exec (q : Query) (knobs probe rest : T) :
    let x := TreeIO.tape (saved q knobs probe rest)
    ∃ work, block.Exec (Pair.setup x [] [] [])
      (Pair.setup x [] (TreeIO.tape (request q)) (TreeIO.tape (PrivateArrayQuotaMountCm.input q))) work := by
  intro x
  have p := Pair.exec (counted q knobs probe rest)
  rw [Pair.input, Pair.output, TreeIO.bin_token, TreeIO.bin_token, TreeIO.bin_token] at p
  exact ⟨_, p⟩

end NumericPrivatePlanInputCm

#print axioms NumericPrivatePlanInputCm.exec
