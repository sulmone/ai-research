/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenDescendantCheckCm

public section

/-! Run the reached ten-screen factor scan and the descendant
acceptance test as one same-field Stage 1 slot. -/
noncomputable section
namespace TenScreenVerifiedDescendantCm

open BitTape BitXCode BitYCost BitTape.Private
open TreeIO (state width tape)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open ConfigurablePrivateScreensCm (Window scan)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2100000

variable {N : ℕ}

@[expose] def number (reader : T) : T :=
  .pair ((T.app (.literal reader) T.arg).fst) .nil

theorem read_number {k C : ℕ} {reader : T} (a : Entry.Setting k N) (get : Call reader a.key a.data C) :
    Call (number reader) a.key (num N) (C+10) := by
  apply Call.body
  exact ((get.run Within.literal Within.arg).left).mono (by omega)

private def attach (numReader : T) : T :=
  .pair (((T.app (.literal numReader) T.arg.fst).mk T.arg).mk (.literal (.bit true))) .nil

private def toggle (_ : View Pair.Port Cell) : Pair.Port → Cmd Cell
  | .second => .push (.bit true)
  | _ => .stay

private def arm := Order.Control.one toggle

private def enabled (v : View Pair.Port Cell) : Bool := v .x == some (.bit false)
private def idle := (Order.Control.one (fun (_ : View Pair.Port Cell) _ => .stay)).draw

private def checkBlock (numReader coords : T) : Block Pair.Port :=
  (arm.seq (TreeIO.body (attach numReader))).seq (TenScreenDescendantCheckCm.block coords)

def block (P : Draw.Block Pair.Port) (numReader coords : T) : Draw.Block Pair.Port :=
  (TenScreenShortDescentCm.block P).seq (Draw.Block.choose enabled (checkBlock numReader coords).draw idle)

def checkPrice (numReader coords ctx : T) (Q r C D W : ℕ)
    (row : PrivateChronological.Row N) (s : State row.endpoint.a) (rs : Records) :=
  let data := TenScreenShortDescentCm.reply ctx row s (.row rs)
  let check := BitPrivateRowVerify.passes N Q r row.endpoint.a s.factors rs
  1 + 1 + TreeIO.bill (attach numReader) data (TenScreenDescendantCheckCm.input ctx row s (.row rs)) true (C+25) +
    1 + TreeIO.bill (TenScreenDescendantCheckCm.program coords) (TenScreenDescendantCheckCm.input ctx row s (.row rs))
      data check (TenScreenDescendantCheckCm.visits N Q r row.endpoint.a D W)

private theorem check_run (numReader coords ctx : T) (Q r C D W : ℕ)
    (row : PrivateChronological.Row N) (s : State row.endpoint.a) (pos : 0 < N)
    (rs : Records) (src : Trial N)
    (n : Call numReader ctx (num N) C) (field : Call coords ctx (.pair (num Q) (num r)) D)
    {coins tail : List Bool} (descent : primes src s.factors coins = some (.row rs, tail))
    (small : width (Private.Log.recordsTree rs) ≤ W) :
    let data := TenScreenShortDescentCm.reply ctx row s (.row rs)
    (checkBlock numReader coords).Exec (state data false)
      (state data (BitPrivateRowVerify.passes N Q r row.endpoint.a s.factors rs))
      (checkPrice numReader coords ctx Q r C D W row s rs) := by
  intro data
  have armed : arm.Exec (state data false) (state data true) 1 := by
    apply Order.Control.exec
    intro i; cases i <;> rfl
  have prepare : Call (attach numReader) data
      (.pair (TenScreenDescendantCheckCm.input ctx row s (.row rs)) (.bit true)) (C+25) := by
    apply Call.body
    let e := TreeIO.frame (attach numReader).left data .nil
    have x : Within T.arg e data 2 := .arg
    have read := n.run Within.literal x.left
    exact ((read.mk x).mk (Within.literal (y := T.bit true))).mono (by omega)
  exact ((armed.seq (TreeIO.one prepare)).seq
    (TenScreenDescendantCheckCm.run_row coords ctx Q r D W row s pos rs src field descent small))

/-- Across a reached ten-screen row and local prime descendants, the
original field supplies both the calls and the retained row test. -/
theorem run_row (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {P : Draw.Block Pair.Port} {src : Trial N}
    (numReader coords ctx : T) (Q r C D : ℕ)
    (n : Call numReader ctx (num N) C) (field : Call coords ctx (.pair (num Q) (num r)) D)
    (pair : PairCode) (caps : Caps) (h b : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N)
    (pos : 0 < N) (windows : Fin 10 → Window) (out : State row.endpoint.a) (W : ℕ)
    (serve : Entry.Served P ctx N W src) {coins middle tail : List Bool} {rs : Records}
    (report : scan rh grh N (List.ofFn windows) (initial row.endpoint.a positive) coins =
      some (some out, middle))
    (descent : primes src out.factors middle = some (.row rs, tail)) :
    SmallPart.value out.factors = row.endpoint.a ∧ rs.map Prod.fst = out.factors ∧ BitYSparse.Origin src rs ∧
    ∃ used work, coins = used ++ tail ∧
      (block P numReader coords).Exec
        (state (TenScreenPrivateSlotCm.input ctx pair caps h b counts row (List.ofFn windows)) true)
        (state (TenScreenShortDescentCm.reply ctx row out (.row rs))
          (BitPrivateRowVerify.passes N Q r row.endpoint.a out.factors rs)) used
        (TenScreenShortDescentCm.screenPrice ctx pair caps h b counts row out (List.ofFn windows)
          (TenScreenPrivateSlotCm.price ctx pair caps h b counts row positive (List.ofFn windows) (some out) (work+1))
          + 1 + TenScreenShortDescentCm.descentPrice ctx row out (.row rs) W + 1 +
          (checkPrice numReader coords ctx Q r C D (FactorScan.bound N W) row out rs + 2)) := by
  obtain ⟨norm, widthReply, used, work, suffix, ran⟩ :=
    TenScreenShortDescentCm.run rh grh ctx pair caps h b counts row positive fits windows out W serve report descent
  have small : width (Private.Log.recordsTree rs) ≤ FactorScan.bound N W :=
    (Private.Source.width_right (FactorScan.tree (.row rs : MainInternalChildLoop.Outcome N Records))).trans widthReply
  have pass := check_run numReader coords ctx Q r C D _ row out pos rs src n field descent small
  have origin := TenScreenShortDescentCm.records_origin (norm.symm ▸ fits) descent
  have guard : enabled (peek (state (TenScreenShortDescentCm.reply ctx row out (.row rs)) false)) = true := rfl
  have check := Draw.Block.choose_yes (D := idle) guard pass.draw
  refine ⟨norm, origin.1, origin.2, used, work, suffix, ?_⟩
  simpa only [block, List.append_nil] using ran.seq check

end TenScreenVerifiedDescendantCm

#print axioms TenScreenVerifiedDescendantCm.run_row
