/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedDictionaryCm
public import BitTapePackFast
public import BitTapeTickets
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedDictionaryCm
import all BitTapePackFast
import all BitTapeTickets

public section

/-! Encode one actual field, prime and slope label as a Brown
ticket input record. -/
noncomputable section
namespace NarrowSourceTicketCellsCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open Walk (cells)
open BandShellRequestsCm (Label)
open BulkMarkedDictionaryCm (key encodeFee)
open private encode encoded from BulkMarkedDictionaryCm

set_option maxRecDepth 26000
set_option maxHeartbeats 4100000

structure Job where
  label : Label
  w : ℕ
  fit : key label < 2^w

@[expose] def packet (j : Job) := T.pair j.label.tree (num j.w)
@[expose] def output (j : Job) := Tickets.plain j.w [key j.label]
@[expose] def room (j : Job) := j.w+encodeFee j.label 3

private theorem fast : Fast packet room (fun j=>cells (output j)) := by
  have a : Fast packet room packet := Fast.input
  have w : Num packet room Job.w :=
    .of_small (Small.scale.mono (fun j=>by unfold room;omega)) a.right
  have k : Num packet room (fun j=>key j.label) := by
    refine ⟨Small.scale.mono (fun j=>(Nat.size_le.mpr j.fit).trans (by unfold room;omega)),?_⟩
    refine ⟨encode T.arg.fst,(fun j=>encodeFee j.label 3),
      Small.scale.mono (fun j=>by unfold room;omega),?_⟩
    intro j ctx
    exact encoded Within.arg.left
  have pad := Packing.low_fast k w (Small.scale.mono (fun j=>by unfold room;omega)) Job.fit
  have fill := Packing.append (a:=fun j : Job=>bits (low (key j.label) j.w))
    (by simpa [bits,low] using (Small.scale.mono (fun j : Job=>show j.w≤room j by unfold room;omega)))
    pad (Fast.const (cells [.last]))
  simpa [Tickets.plain,ScaleRun.maskRow,output,List.flatMap_cons] using fill

def code : T := .pair (BitYSeed.body fast) .nil
def visits (j : Job) := (room j+2)^BitYSeed.exp fast

theorem counted (j : Job) :
    Call code (packet j) (cells (output j)) (visits j) :=
  Call.body (BitYSeed.priced fast j code)

end NarrowSourceTicketCellsCm

#print axioms NarrowSourceTicketCellsCm.counted
