/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ConfigurablePrivateSupplyCm
public import BitTapePrivateCaptureSlot
import all BitTapePrivateCaptureSlot

public section

/-! Mount the configured scanner on Brown's accepted private class row.
The original row accompanies the accepted factor record through the
paid screen, and a discarded screen emits no row. -/
noncomputable section
namespace TenScreenPrivateSlotCm

open BitTape
open BitXCode (T num)
open BitYCost (Call Within)
open BitYPrivate (rowTree factorsTree)
open MainPrivateScreenReports (State initial)
open MainPrivateScreenScan (Caps Counts)
open PrivateCanonicalProduct (PairCode)
open BitTape.Private.Capture.Slot (accept model)
open ConfigurablePrivateScreensCm (Window packet windowsTree answer scan)
open TreeIO (state)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

variable {N : ℕ}

@[expose] def input (context : T) (pair : PairCode) (caps : Caps) (countdown credit : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (windows : List Window) : T :=
  .pair (accept (model N context pair caps countdown credit counts) row) (windowsTree windows)

@[expose] def output (row : PrivateChronological.Row N) : Option (State row.endpoint.a) → T
  | none => .nil
  | some s => .pair (rowTree row) (factorsTree s.factors)

private def prepareBody : T :=
  let row := T.arg.fst
  let n := row.snd.snd.fst.fst
  let a := row.snd.fst.fst.fst
  let acc := T.mk (.literal .nil) (a.mk (.literal BitYScreen.proofData))
  let asked := n.mk (acc.mk T.arg.snd)
  asked.mk (.literal (.bit true))

private def prepareCode : T := .pair prepareBody .nil

private def commitBody : T :=
  let result := T.arg.fst
  let row := T.arg.snd.fst.snd.fst
  .branch result (.literal (.pair .nil .nil))
    ((row.mk result.snd).mk (.literal .nil))

private def commitCode : T := .pair commitBody .nil

def block : Draw.Block Pair.Port :=
  Suspend.step prepareCode commitCode ConfigurablePrivateScreensCm.block

private theorem prepare (context : T) (pair : PairCode) (caps : Caps) (countdown credit : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (windows : List Window) :
    Call prepareCode (input context pair caps countdown credit counts row windows)
      (.pair (packet N (initial row.endpoint.a positive) windows) (.bit true)) 100 := by
  apply Call.body
  let e := TreeIO.frame prepareBody (input context pair caps countdown credit counts row windows) .nil
  have arg : Within T.arg e (input context pair caps countdown credit counts row windows) 2 := .arg
  have rowContext := arg.left
  have n := rowContext.right.right.left.left
  have a := rowContext.right.left.left.left
  have formed := (Within.literal (y := T.nil)).mk (a.mk (Within.literal (y := BitYScreen.proofData)))
  have asked := n.mk (formed.mk arg.right)
  exact (asked.mk (Within.literal (y := T.bit true))).mono (by decide)

private theorem commit (context : T) (pair : PairCode) (caps : Caps) (countdown credit : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (windows : List Window) (result : Option (State row.endpoint.a)) :
    Call commitCode (.pair (answer result) (input context pair caps countdown credit counts row windows))
      (.pair (output row result) (.bit false)) 50 := by
  apply Call.body
  let e := TreeIO.frame commitBody (.pair (answer result)
    (input context pair caps countdown credit counts row windows)) .nil
  have arg : Within T.arg e (.pair (answer result)
    (input context pair caps countdown credit counts row windows)) 2 := .arg
  cases result with
  | none =>
    exact (arg.left.no (Within.literal (y := .pair .nil .nil))).mono (by decide)
  | some s =>
    have r := arg.right.left.right.left
    exact (arg.left.yes ((r.mk arg.left.right).mk (Within.literal (y := T.nil)))).mono (by decide)

def price (context : T) (pair : PairCode) (caps : Caps) (countdown credit : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (windows : List Window)
    (result : Option (State row.endpoint.a)) (screenWork : ℕ) : ℕ :=
  Suspend.roundFee prepareCode commitCode (input context pair caps countdown credit counts row windows)
    (packet N (initial row.endpoint.a positive) windows) (answer result) (output row result)
    true false 100 50 screenWork

/-- The ten-window run is mounted on the same accepted class-row tree
that enters Brown's printed private slot. -/
theorem run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (context : T) (pair : PairCode) (caps : Caps) (countdown credit : ℕ) (counts : Counts)
    (row : PrivateChronological.Row N) (positive : 0 < row.endpoint.a) (fits : row.endpoint.a ≤ N)
    (windows : Fin 10 → Window) {coins tail : List Bool} {result : Option (State row.endpoint.a)}
    (read : scan rh grh N (List.ofFn windows) (initial row.endpoint.a positive) coins =
      some (result, tail)) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (state (input context pair caps countdown credit counts row (List.ofFn windows)) true)
        (state (output row result) false) used
        (price context pair caps countdown credit counts row positive (List.ofFn windows) result (work + 1)) := by
  obtain ⟨used, work, split, step, _⟩ :=
    ConfigurablePrivateScreensCm.ten_exec windows (initial row.endpoint.a positive) fits read
  exact ⟨used, work, split, Suspend.go
    (prepare context pair caps countdown credit counts row positive (List.ofFn windows)) step
    (commit context pair caps countdown credit counts row (List.ofFn windows) result)⟩

end TenScreenPrivateSlotCm

#print axioms TenScreenPrivateSlotCm.run
