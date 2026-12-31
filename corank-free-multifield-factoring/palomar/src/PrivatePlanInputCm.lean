/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateSharedBootCm
public import PrivateArrayQuotaMountCm
public import EnumeratedScheduleCm
public import Batteries.Tactic.OpenPrivate
import all EnumeratedScheduleCm

public section

/-! Read the private rates and chosen index from the actual schedule.
Prepare the shared-class request and the numeric raw-array request. -/
noncomputable section
namespace PrivatePlanInputCm

open BitTape BitXCode BitYCost
open MainPrivateScreenScan (Caps)
open PrivateArrayQuotaMountCm (Query)
open private selected from EnumeratedScheduleCm

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

@[expose] def caps : Caps := ⟨fun _ => 0, 0, 1⟩

@[expose] def context (k : ℕ) : T := .pair (.pair .nil (.pair (num k) .nil)) .nil

theorem correct_key (k : ℕ) : BitTape.Private.Capture.Slot.bootBand (context k) = num k := by rfl

@[expose] def rates (q : Query) : T := .pair (num q.bNum) (.pair (num q.bDen)
  (.pair (num q.slackNum) (num q.slackDen)))

@[expose] def saved (q : Query) (knobs probe rest : T) :=
  EnumeratedScheduleCm.packet q.N (.pair knobs (.pair probe (.pair (rates q) rest)))

private def write (x : T) := T.app (.literal (.pair TreeIO.write .nil)) (.mk x (.literal .nil))

private def body : T :=
  let n := T.arg.fst.fst
  let k := T.arg.snd
  let ctx := T.mk (T.mk (.literal .nil) (T.mk k (.literal .nil))) (.literal .nil)
  let raw := T.mk n T.arg.fst.snd.snd.snd.fst
  let shared := T.mk (T.mk k n) (T.mk ctx (.literal (BitTape.Private.Capture.config caps)))
  .mk (write shared) (write raw)

private def decodePlan : T := .fst (.app (.literal (.pair TreeIO.parse .nil)) T.env.fst)

def code : T := .app (.lam body) (.mk decodePlan OpenBoot.indexCode)

def block := Pair.block code

@[expose] def room (q : Query) (k : ℕ) (knobs probe rest : T) :=
  40 * (TreeIO.width (saved q knobs probe rest) +
    TreeIO.width (PrivateSharedBootCm.input q.N k (context k) caps) +
    TreeIO.width (PrivateArrayQuotaMountCm.input q)) + 16 * (k.size+1) + 150

theorem counted (q : Query) (knobs probe rest : T) (k limit : ℕ) :
    let x := saved q knobs probe rest
    let a := PrivateSharedBootCm.input q.N k (context k) caps
    let b := PrivateArrayQuotaMountCm.input q
    Within code (BitXCursor.Heap.inputCode (TreeIO.token x) (BitYBatch.pack k limit) [])
      (.pair (num (TreeIO.token a)) (num (TreeIO.token b))) (room q k knobs probe rest) := by
  intro x a b
  let e := BitXCursor.Heap.inputCode (TreeIO.token x) (BitYBatch.pack k limit) []
  have wire : Within T.env.fst e (num (TreeIO.token x)) 2 := Within.env.left
  rw [TreeIO.number] at wire
  have read := TreeIO.reads x [] .nil
  rw [List.append_nil] at read
  have source := (Within.app Within.literal wire read).left
  have tag := selected (TreeIO.token x) k limit
  let ctx := TreeIO.frame body (.pair x (num k)) e
  have v : Within .arg ctx (.pair x (num k)) 2 := Within.arg
  have n := v.left.left
  have sharedCtx := ((Within.literal (y := T.nil)).mk (v.right.mk (Within.literal (y := T.nil)))).mk
    (Within.literal (y := T.nil))
  have pair := (v.right.mk n).mk (sharedCtx.mk (Within.literal (y := BitTape.Private.Capture.config caps)))
  have raw := n.mk v.left.right.right.right.left
  have first := TreeIO.writes a [] .nil
  have second := TreeIO.writes b [] .nil
  rw [List.append_nil] at first second
  have call := (Within.app Within.literal (pair.mk Within.literal) first).mk
    (Within.app Within.literal (raw.mk Within.literal) second)
  rw [← TreeIO.number, ← TreeIO.number] at call
  have h := Within.app Within.lam (source.mk tag) call
  have width : TreeIO.width x = TreeIO.width (saved q knobs probe rest) := rfl
  have wa : TreeIO.width a = TreeIO.width (PrivateSharedBootCm.input q.N k (context k) caps) := rfl
  have wb : TreeIO.width b = TreeIO.width (PrivateArrayQuotaMountCm.input q) := rfl
  exact h.mono (by unfold room; omega)

theorem exec (q : Query) (knobs probe rest : T) (k limit : ℕ) :
    let x := TreeIO.tape (saved q knobs probe rest)
    let a := TreeIO.tape (PrivateSharedBootCm.input q.N k (context k) caps)
    let b := TreeIO.tape (PrivateArrayQuotaMountCm.input q)
    ∃ work, block.Exec (Pair.setup x (Compact.bin (BitYBatch.pack k limit)) [] []) (Pair.setup x [] a b) work := by
  intro x a b
  have converted := Pair.exec (counted q knobs probe rest k limit)
  rw [Pair.input, Pair.output, TreeIO.bin_token, TreeIO.bin_token, TreeIO.bin_token] at converted
  exact ⟨_, converted⟩

end PrivatePlanInputCm

#print axioms PrivatePlanInputCm.exec
