/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedLedgersCm
public import SignedViewPayloadCm

public section

/-! Read each original scalar from the same retained private frame.
Emit the native positional picker view without rebuilding the row. -/
noncomputable section
namespace RetainedScalarViewCm

open BitTape BitXCode BitYFeasible BitTape.Packing
open InitialMainSignedLedgerCm (ReachedRow)
open TreeIO (width tape)
open Walk (cells glyph)
open scoped Classical

set_option maxRecDepth 29500
set_option maxHeartbeats 5200000

structure Item where
  N : ℕ
  positive : 0 < N
  field : ℕ
  lo : ℕ
  hi : ℕ
  row : ReachedRow N

@[expose] def Item.value (r : Item) := r.row.row.original.scalar.val
@[expose] def Item.src (r : Item) := r.row.output r.field r.lo r.hi
@[expose] def Item.ctx (r : Item) := num r.N.size
@[expose] def Item.work (r : Item) := r.N.size + 2
@[expose] def view (r : Item) := Tickets.plain r.N.size [r.value]
@[expose] def emitted (r : Item) := SignedViewPayloadCm.frame (view r)

private def input (r : Item) := T.pair r.src r.ctx

private theorem cells_tree (ls : List Cell) : cells ls = BitYList.tree glyph ls := by
  induction ls with
  | nil => rfl
  | cons x xs ih => change T.pair (glyph x) (cells xs) = _; rw [ih]; rfl

private def tail : List Cell := [.bit true,.bit false,.bit false,.last]

private def triples (bs : List Cell) : List Cell :=
  bs.flatMap (fun b => [.bit false,.bit false,b]) ++ tail

private theorem triples_eq (bs : List Cell) :
    bs.foldr (fun b rest => .bit false :: .bit false :: b :: rest) tail = triples bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons, ih, triples, List.flatMap_cons, List.cons_append, List.nil_append]

private theorem payload (bs : List Bool) :
    SignedViewPayloadCm.frame (ScaleRun.maskRow bs) = .mark :: triples (bits bs) := by
  have encode : bits (MaterializedLedgerDecode.encodePayload (bits bs)) =
      (bits bs).flatMap (fun b => [.bit false,.bit false,b]) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      cases b <;> simp only [bits, MaterializedLedgerDecode.encodePayload, MaterializedLedgerDecode.encodeCell,
        List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append] at ih ⊢ <;> rw [ih]
  have joined : MaterializedLedgerDecode.encodePayload (ScaleRun.maskRow bs) =
      MaterializedLedgerDecode.encodePayload (bits bs) ++ [true,false,false] := by
    simp [ScaleRun.maskRow, MaterializedLedgerDecode.encodePayload, MaterializedLedgerDecode.encodeCell]
  simp only [SignedViewPayloadCm.frame,Pick.record,Pick.header,ScaleRun.maskRow] at joined ⊢
  rw [joined]
  change [.mark] ++ (bits (MaterializedLedgerDecode.encodePayload (bits bs) ++ [true,false,false]) ++ [.last]) = _
  have parts : bits (MaterializedLedgerDecode.encodePayload (bits bs) ++ [true,false,false]) =
      bits (MaterializedLedgerDecode.encodePayload (bits bs)) ++ [.bit true,.bit false,.bit false] := by
    simp [bits]
  rw [parts,encode]
  simp [triples,tail,List.append_assoc]

theorem fast : Emits Item.src Item.ctx Item.work emitted Item.ctx := by
  have raw : Fast input Item.work input := Fast.input
  have widthBound : Small Item.work (fun r => r.N.size) :=
    Small.scale.mono (fun r => by unfold Item.work; omega)
  have fit (r : Item) : r.value < 2^r.N.size := by
    let : NeZero r.N := ⟨r.positive.ne'⟩
    exact (ZMod.val_lt r.row.row.original.scalar).trans (Nat.lt_size_self _)
  have payloadValue : Fast input Item.work (fun r => num r.value) := by
    have source := raw.left.left.left.right.left
    apply BitYList.equal source
    rintro ⟨N,positive,field,lo,hi,row⟩
    cases N with
    | zero => exact (Nat.lt_irrefl _ positive).elim
    | succ k => rfl
  let number : Num input Item.work Item.value :=
    ⟨widthBound.mono (fun r => Nat.size_le.mpr (fit r)),payloadValue⟩
  let w : Num input Item.work (fun r => r.N.size) := Num.of_small widthBound raw.right
  let data := fun r : Item => bits (low r.value r.N.size)
  have len : Small Item.work (fun r => (data r).length) := by
    simpa [data,bits,low] using widthBound
  have one : Fast input Item.work (fun r => cells (data r)) := low_fast number w widthBound fit
  have listed : Fast input Item.work (fun r => BitYList.tree glyph (data r)) := BitYList.equal one (fun r => cells_tree _)
  let step := fun (_ : Item) (b : Cell) (rest : List Cell) => .bit false :: .bit false :: b :: rest
  have encoded : Fast input Item.work (fun r => cells ((data r).foldr (step r) tail)) := by
    apply BitYList.fold (pack:=glyph) (step:=step) (start:=fun _=>tail) len listed (Fast.const _)
    exact (Fast.const (glyph (.bit false))).pair ((Fast.const (glyph (.bit false))).pair
      (BitYList.front.pair BitYList.previous))
  have tagged := BitYList.equal (cons .mark (BitYList.equal encoded (fun r => congrArg cells (triples_eq (data r)))))
    (fun r => congrArg cells (payload (low r.value r.N.size)).symm)
  exact BitYList.equal (tagged.pair raw.right) (fun r => by
    simp [emitted,view,Tickets.plain])

@[expose] def program := Wire.walk fast.code

theorem reached (N field lo hi limit : ℕ) (positive : 0<N) (rs : List (ReachedRow N))
    (room : N.size+2 ≤ limit) (ctx : width (num N.size) ≤ limit)
    (fits : ∀ r ∈ rs, width (r.output field lo hi) ≤ limit ∧
      (emitted ⟨N,positive,field,lo,hi,r⟩).length ≤ limit) :
    program.Exec (Once.bank (tape (num N.size)) (batch (ReachedRow.output field lo hi) rs))
      (Once.bank (tape (num N.size))
        (LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val]))))
      (Walk.price fast.code (fast.fee limit) rs.length) := by
  let read (r : ReachedRow N) : Item := ⟨N,positive,field,lo,hi,r⟩
  have run := Walk.all (f:=ReachedRow.output field lo hi) (g:=fun r => emitted (read r)) rs (num N.size)
    (fun r hr => fast.step (read r) room (fits r hr).1 ctx ctx (fits r hr).2)
  have wire := Wire.walk_run run
  have eq : rs.flatMap (fun r => emitted (read r)) =
      LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val])) := by
    rw [SignedViewPayloadCm.archive,List.flatMap_map]
    rfl
  rwa [eq] at wire

end RetainedScalarViewCm

#print axioms RetainedScalarViewCm.reached
