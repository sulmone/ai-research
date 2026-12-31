/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainPaidFactorScanCm
public import InitialMainSignedReachedCm
public import Batteries.Tactic.OpenPrivate
public import CappedPrivateDescendantSlotCm
import all CappedPrivateDescendantSlotCm
import all InitialMainSignedReachedCm

public section

/-! Carry the actual prime-callback fare through the unchanged checked
row and signed archive writers. -/
noncomputable section
namespace MainPaidSignedRowCm

open BitTape BitXCode BitYCost BitTape.Private
open TreeIO (state width)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open CappedPrivateDescendantSlotCm (Row result)
open BitDirectPrivateSlots (Trial primes)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

variable {N : ℕ}

namespace Slot
open CappedPrivateDescendantSlotCm (input output verifyPrice commit commit_row)
open private prepare prepare_run commit_other from CappedPrivateDescendantSlotCm

def price (ctx field : T) (Q r C W fare i : ℕ) (row : Row N) (o : Outcome N Records) : ℕ :=
  Suspend.roundFee prepare (commit field) (input ctx i row) (FactorScan.input ctx row.factors)
    (FactorScan.tree o) (output i (result Q r row o)) true false 35
    (verifyPrice N Q r row.original.endpoint.a C (FactorScan.bound N W))
    (MainPaidFactorScanCm.price N W (width ctx) fare row.factors.length)

/-- Open the full stored factor list and verify the returned words.
The row ordinal survives even if the callback rejects the row. -/
theorem run {P : Draw.Block Pair.Port} {src : Trial N}
    (field ctx : T) (Q r C W fare i : ℕ) (row : Row N) (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (read : Call field ctx (.pair (num Q) (num r)) C) (serve : MainPaidFactorScanCm.Served P ctx N W fare src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      (CappedPrivateDescendantSlotCm.block P field).Exec (state (input ctx i row) true) (state (output i (result Q r row o)) false)
        used (price ctx field Q r C W fare i row o) := by
  have prod : SmallPart.value row.factors ≤ N := row.norm.symm ▸ fits
  obtain ⟨used, suffix, small, called⟩ := MainPaidFactorScanCm.exec serve row.legal prod reached
  have commitOK : Call (commit field)
      (.pair (FactorScan.tree o) (input ctx i row)) (.pair (output i (result Q r row o)) (.bit false))
      (verifyPrice N Q r row.original.endpoint.a C (FactorScan.bound N W)) := by
    cases o with
    | failed => exact commit_other field ctx Q r C _ i row .failed (by nofun)
    | factor d proper => exact commit_other field ctx Q r C _ i row (.factor d proper) (by nofun)
    | row rs =>
      have labels := (BitYSparse.primes_origin src row.factors coins tail rs reached).1
      have width := (Private.Source.width_right (FactorScan.tree (.row rs : Outcome N Records))).trans small
      exact commit_row field ctx Q r C _ i row rs pos read labels width
  exact ⟨used, suffix, Suspend.go (prepare_run ctx i row) called commitOK⟩

theorem price_split (ctx field : T) (Q r C W fare i : ℕ) (row : Row N) (o : Outcome N Records) :
    price ctx field Q r C W fare i row o =
      price ctx field Q r C W 0 i row o + row.factors.length * fare := by
  simp only [price,Suspend.roundFee,MainPaidFactorScanCm.price,Nat.mul_zero,Nat.add_zero]
  omega

end Slot

open InitialMainSignedReachedCm (input commitFee)
open private prepare commit prepare_call commit_call from InitialMainSignedReachedCm

def price (ctx field : T) (occurrence lo hi Q r C W fare i : ℕ) (row : Row N) (o : Outcome N Records) :=
  let reply := result Q r row o
  Suspend.roundFee prepare commit (input occurrence lo hi ctx i row)
    (CappedPrivateDescendantSlotCm.input ctx i row) (CappedPrivateDescendantSlotCm.output i reply)
    (InitialMainSignedRowCm.output occurrence lo hi i row reply) true false 12
    (commitFee occurrence lo hi reply) (Slot.price ctx field Q r C W fare i row o)

theorem run {P : Draw.Block Pair.Port} {src : Trial N}
    (field ctx : T) (occurrence lo hi Q r C W fare i : ℕ) (row : Row N)
    (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (read : Call field ctx (.pair (num Q) (num r)) C) (serve : MainPaidFactorScanCm.Served P ctx N W fare src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o,tail)) :
    ∃ used, coins=used++tail ∧
      (InitialMainSignedReachedCm.block P field).Exec (state (input occurrence lo hi ctx i row) true)
        (state (InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o)) false)
        used (price ctx field occurrence lo hi Q r C W fare i row o) := by
  obtain ⟨used, suffix, checked⟩ :=
    Slot.run field ctx Q r C W fare i row pos fits read serve reached
  exact ⟨used, suffix, Suspend.go (prepare_call occurrence lo hi ctx i row) checked
    (commit_call occurrence lo hi ctx i row _)⟩

theorem price_split (ctx field : T) (occurrence lo hi Q r C W fare i : ℕ)
    (row : Row N) (o : Outcome N Records) :
    price ctx field occurrence lo hi Q r C W fare i row o =
      price ctx field occurrence lo hi Q r C W 0 i row o + row.factors.length * fare := by
  dsimp only [price,Suspend.roundFee]
  rw [Slot.price_split ctx field Q r C W fare i]
  omega

end MainPaidSignedRowCm

#print axioms MainPaidSignedRowCm.Slot.run
#print axioms MainPaidSignedRowCm.run
#print axioms MainPaidSignedRowCm.price_split
