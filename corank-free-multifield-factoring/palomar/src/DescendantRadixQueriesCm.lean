/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateFirstBandCm
public import PrivateRadixQueriesCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRadixQueriesCm

public section

/-! Build radix tickets from the actual numbered Main descendant
request rows. A boundary ticket retains each original row ordinal
even when no first-band prime is required. -/
noncomputable section
namespace DescendantRadixQueriesCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open PrivateRadixQueriesCm (Tape Cap bank keys plainRoom)
open private plainFast plainRuns plainLink ticketLink flatten serialize from PrivateRadixQueriesCm

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

@[expose] def start (m : Store Cap Cell) (w : ℕ) (rs : List (List ℕ)) : Store Tape Cell :=
  bank (PrivateCompletionMaskCm.bank m (Walk.place (Survey.records rs 0) .nil []) [])
    (tape (num w)) (Tickets.template w) []

@[expose] def output (m : Store Cap Cell) (w : ℕ) (rs : List (List ℕ)) : Store Tape Cell :=
  bank (PrivateCompletionMaskCm.bank m (Walk.place (Tickets.plain w (keys rs 0)) .nil []) [])
    (tape (num w)) [] (Lookup.requests w (keys rs 0).zipIdx)

def block := flatten.seq serialize

def fee (w : ℕ) (rs : List (List ℕ)) :=
  Walk.price plainFast.code (plainRoom w) rs.length + 1 + Tickets.price w (keys rs 0).length

theorem exec (m : Store Cap Cell) (w : ℕ) (rs : List (List ℕ))
    (rowWidth : Survey.largest rs ≤ w) (fits : ∀ k ∈ keys rs 0, k < 2^w) :
    block.Exec (start m w rs) (output m w rs) (fee w rs) := by
  let ids := keys rs 0
  let clock := Tickets.template w
  let widthTape := tape (num w)
  let plain := bank (PrivateCompletionMaskCm.bank m (Walk.place (Tickets.plain w ids) .nil []) [])
    widthTape clock []
  have a := plainLink.subrun (plainRuns w 0 rs rowWidth fits).exec (m:=start m w rs) (s:=plain)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (p|u)) | (b|v)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; rfl
      · cases b <;> rfl
      · cases v; rfl)
  have b := ticketLink.invoke Tickets.stopped (Tickets.run w ids) (m:=plain) (s:=output m w rs)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro ((_ | (p|u)) | (b|v)) h
      · rfl
      · cases p <;> rfl
      · cases u; rfl
      · cases b <;> first | rfl | cases h
      · cases v; cases h)
  exact a.seq b

end DescendantRadixQueriesCm

#print axioms DescendantRadixQueriesCm.exec
