module

public import InitialMainSignedRowCm
public import CappedPrivateDescendantSlotCm
public import PrivateDescendantTagsCm

public section

/-! Mount the signed-row encoder on the reached verified descendant
callback and retain its exact first-band receipt alongside the scalar. -/
noncomputable section
namespace InitialMainSignedReachedCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state)
open BitTape.Private
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open CappedPrivateDescendantSlotCm (Row result)
open BitDirectPrivateSlots (Trial primes)

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 2600000

variable {N : ℕ}

@[expose] def input (occurrence lo hi : ℕ) (ctx : T) (i : ℕ) (row : Row N) : T :=
  .pair (num occurrence) (.pair (BandLowerDependenciesCm.bounds lo hi)
    (CappedPrivateDescendantSlotCm.input ctx i row))

private def prepare : T :=
  .pair (T.arg.snd.snd.mk (.literal (.bit true))) .nil

private theorem prepare_call (occurrence lo hi : ℕ) (ctx : T) (i : ℕ) (row : Row N) :
    Call prepare (input occurrence lo hi ctx i row)
      (.pair (CappedPrivateDescendantSlotCm.input ctx i row) (.bit true)) 12 := by
  apply Call.body
  exact (Within.arg.right.right.mk Within.literal).mono (by decide)

private def commitBody : T :=
  let o := T.arg.fst
  let old := T.arg.snd
  let encoded := T.app (.literal PrivateDescendantTagsCm.program) (old.snd.fst.mk o)
  let request := old.fst.mk (old.snd.snd.snd.snd.mk encoded.fst)
  let reply := T.app (.literal InitialMainSignedRowCm.program) request
  reply.fst.mk (.literal (.bit false))

private def commit : T := .pair commitBody .nil

@[expose] def commitFee (occurrence lo hi : ℕ) (o : Outcome N Records) : ℕ :=
  PrivateDescendantTagsCm.cost lo hi o + InitialMainSignedRowCm.steps occurrence o + 75

private theorem commit_call (occurrence lo hi : ℕ) (ctx : T) (i : ℕ) (row : Row N)
    (o : Outcome N Records) :
    Call commit (.pair (CappedPrivateDescendantSlotCm.output i o) (input occurrence lo hi ctx i row))
      (.pair (InitialMainSignedRowCm.output occurrence lo hi i row o) (.bit false))
      (commitFee occurrence lo hi o) := by
  apply Call.body
  let datum := T.pair (CappedPrivateDescendantSlotCm.output i o) (input occurrence lo hi ctx i row)
  let ρ := TreeIO.frame commitBody datum .nil
  have x : Within .arg ρ datum 2 := .arg
  have tags := (PrivateDescendantTagsCm.counted lo hi i o).run Within.literal
    (x.right.right.left.mk x.left)
  have request := x.right.left.mk (x.right.right.right.right.right.mk tags.left)
  have encoded := (InitialMainSignedRowCm.counted occurrence lo hi i row o).run Within.literal request
  exact (encoded.left.mk Within.literal).mono (by unfold commitFee; omega)

def block (P : Draw.Block Pair.Port) (field : T) :=
  Suspend.step prepare commit (CappedPrivateDescendantSlotCm.block P field)

def price (ctx field : T) (occurrence lo hi Q r C W i : ℕ) (row : Row N) (o : Outcome N Records) :=
  let reply := result Q r row o
  Suspend.roundFee prepare commit (input occurrence lo hi ctx i row)
    (CappedPrivateDescendantSlotCm.input ctx i row) (CappedPrivateDescendantSlotCm.output i reply)
    (InitialMainSignedRowCm.output occurrence lo hi i row reply) true false 12
    (commitFee occurrence lo hi reply) (CappedPrivateDescendantSlotCm.price ctx field Q r C W i row o)

theorem run {P : Draw.Block Pair.Port} {src : Trial N}
    (field ctx : T) (occurrence lo hi Q r C W i : ℕ) (row : Row N)
    (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (read : Call field ctx (.pair (num Q) (num r)) C) (serve : Entry.Served P ctx N W src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o,tail)) :
    ∃ used, coins=used++tail ∧
      (block P field).Exec (state (input occurrence lo hi ctx i row) true)
        (state (InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o)) false)
        used (price ctx field occurrence lo hi Q r C W i row o) := by
  obtain ⟨used, suffix, checked⟩ :=
    CappedPrivateDescendantSlotCm.run field ctx Q r C W i row pos fits read serve reached
  exact ⟨used, suffix, Suspend.go (prepare_call occurrence lo hi ctx i row) checked
    (commit_call occurrence lo hi ctx i row _)⟩

end InitialMainSignedReachedCm

#print axioms InitialMainSignedReachedCm.run
