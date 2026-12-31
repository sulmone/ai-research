/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenShortDescentCm
public import BitTapePrivateFactorTest
import all BitTapePrivateFactorTest

public section

/-! Check the returned Main descendant words at the same resident
field coordinates and the original endpoint norm. -/
noncomputable section
namespace TenScreenDescendantCheckCm

open BitTape BitXCode BitYCost BitTape.Private
open MainInternalChildLoop (Outcome)
open MainPrivateScreenReports (State)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open TreeIO (state width)

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2050000

variable {N a : ℕ}

private def coordinatesBody : T := T.arg.snd.fst.mk T.arg.snd.snd.fst

def coordinates (reader : T) : T :=
  .pair (.app (.lam coordinatesBody) (.app (.literal reader) .arg)) .nil

theorem read_coordinates {k C : ℕ} {reader : T} (a : Entry.Setting k N)
    (get : Call reader a.key a.data C) :
    Call (coordinates reader) a.key (.pair (num a.s.Q) (num a.s.r)) (C+20) := by
  apply Call.body
  let e := TreeIO.frame (coordinates reader).left a.key .nil
  have looked := get.run (Within.literal (ρ := e)) (Within.arg (x := a.key))
  have x : Within T.arg (TreeIO.frame coordinatesBody a.data e) a.data 2 := .arg
  exact (Within.app Within.lam looked (x.right.left.mk x.right.right.left)).mono (by omega)

@[expose] def input (ctx : T) (row : PrivateChronological.Row N) (s : State row.endpoint.a)
    (result : Outcome N Records) : T :=
  .pair (num N) (TenScreenShortDescentCm.reply ctx row s result)

private def returned (x : T) : T := x.snd.snd.snd.snd

private def verifyBody : T :=
  let data := T.outer.fst
  let kept := data.snd
  let norm := kept.snd.fst.fst.fst
  let req := data.fst.mk (T.arg.fst.mk (T.arg.snd.mk (norm.mk (returned data).snd)))
  kept.mk (T.app (.literal FactorScan.testCode) req)

private def body (field : T) : T :=
  let ret := returned T.arg
  let keep := T.arg.snd
  let no := keep.mk (.literal (.bit false))
  let yes := T.app (.lam verifyBody) (T.app (.literal field) keep.fst)
  .branch ret.fst no (.branch ret.fst.snd yes no)

def program (field : T) : T := .pair (body field) .nil
def block (field : T) : Block Pair.Port := TreeIO.body (program field)

@[expose] def visits (N Q r a C W : ℕ) := C + FactorScan.testPrice N Q r a W + 110

/-- Run the arithmetic acceptance gate on the actual descendant
word and leave the unchanged row at its verified status. -/
theorem run_row (field ctx : T) (Q r C W : ℕ) (row : PrivateChronological.Row N)
    (s : State row.endpoint.a) (pos : 0 < N) (rs : Records) (src : Trial N)
    (sameField : Call field ctx (.pair (num Q) (num r)) C)
    {coins tail : List Bool} (reached : primes src s.factors coins = some (.row rs, tail))
    (small : width (Private.Log.recordsTree rs) ≤ W) :
    let data := input ctx row s (.row rs)
    let checked := BitPrivateRowVerify.passes N Q r row.endpoint.a s.factors rs
    (block field).Exec (state data true) (state (TenScreenShortDescentCm.reply ctx row s (.row rs)) checked)
      (TreeIO.bill (program field) data (TenScreenShortDescentCm.reply ctx row s (.row rs)) checked
        (visits N Q r row.endpoint.a C W)) := by
  intro data checked
  apply TreeIO.one
  apply Call.body
  let e := TreeIO.frame (body field) data .nil
  have x : Within T.arg e data 2 := .arg
  have labels := (BitYSparse.primes_origin src s.factors coins tail rs reached).1
  have located := sameField.run Within.literal x.right.left
  let localEnv := TreeIO.frame verifyBody (.pair (num Q) (num r)) e
  have arg : Within T.arg localEnv (.pair (num Q) (num r)) 2 := .arg
  have old : Within T.outer localEnv e 3 := .outer
  have d := old.left
  have records := d.right.right.right.right.right
  have a := d.right.right.left.left.left
  have query := d.left.mk (arg.left.mk (arg.right.mk (a.mk records)))
  have test := (FactorScan.test_call (W := W) pos labels small).run Within.literal query
  have next := Within.app Within.lam located (d.right.mk test)
  have tag := x.right.right.right.right.left
  exact (tag.yes (tag.right.no next)).mono (by unfold visits; omega)

theorem certified {s : State a} {Q r : ℕ} {rs : Records}
    (checked : BitPrivateRowVerify.passes N Q r a s.factors rs = true) :
    rs.map Prod.fst = s.factors ∧ PrivateWordProduct.units N Q r rs ∧
      PrivateWordProduct.value N Q r rs = (a : ZMod N) :=
  (BitPrivateRowVerify.passes_iff N Q r a s.factors rs).mp checked

end TenScreenDescendantCheckCm

#print axioms TenScreenDescendantCheckCm.run_row
