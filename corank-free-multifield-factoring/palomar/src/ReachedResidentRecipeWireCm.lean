/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ResidentFieldRecipeCm
public import BitTapeSupplyWord
import all BitTapeSupplyWord

@[expose] public section

/-! Serialize the numeric resident recipe into the native field
descriptor: field ID, input size, scaled root, low word and leading
coefficient. The word coefficients come from the reached tree. -/
noncomputable section
namespace ReachedResidentRecipeWireCm

open BitTape BitTape.Packing BitTape.Order
open BitTape.Packing.Walk (cells)
open BitTape.Order.Stream (word)
open BitTape.Supply (Encoded)
open BitXCode (T num integer)
open BitYFeasible (Small Fast Num)
open BitYReconstruct (wordTree)
open SelectedSignedFieldPacketCm (Recipe)

set_option maxHeartbeats 1700000
set_option maxRecDepth 30000

structure Request where
  N : ℕ
  r : Recipe N

def input (q : Request) : T :=
  .pair (num q.N) (.pair (num q.r.field)
    (.pair (wordTree q.r.modulus) (.pair (integer q.r.ownLeading) (num q.r.root.val))))

def weight (q : Request) :=
  q.N.size + q.r.field.size + q.r.modulus.length + q.r.ownLeading.natAbs.size +
    q.r.root.val.size + (q.r.modulus.map (·.natAbs.size)).sum

def wire (q : Request) :=
  Params.piece (bits (Pick.Content.nat.put q.r.field)) (Height.nat q.N) (Evaluate.enc q.r.root)
    (word q.r.modulus) (Add.term q.r.ownLeading)

private theorem coefficient_size (q : Request) (a : ℤ) (member : a ∈ q.r.modulus) :
    a.natAbs.size ≤ (q.r.modulus.map (·.natAbs.size)).sum := by
  have chosen : a.natAbs.size ∈ q.r.modulus.map (·.natAbs.size) := List.mem_map_of_mem member
  exact List.single_le_sum (fun b _=>Nat.zero_le b) _ chosen

theorem shaped {N k : ℕ} (F : NativeMixedLedger.Family N k)
    (j : NativeMixedLedger.FieldSlot k) (pos : 0 < N) :
    input ⟨N, ResidentFieldRecipeCm.recipe F j⟩ =
      .pair (num N) (ResidentFieldRecipeCm.output F j) := by
  unfold input ResidentFieldRecipeCm.recipe ResidentFieldRecipeCm.output BitYReconstruct.proposalTree
  rw [BitYPre.residue_pos pos]

theorem encoded : Encoded input weight wire := by
  have read : Fast input weight input := Fast.input
  have tail := Packing.second read
  have rest := Packing.second tail
  have numerics := Packing.second rest
  have scale : Small weight weight := Small.scale
  have field : Num input weight (fun q => q.r.field) := ⟨
    scale.mono (fun q => by unfold weight; omega), Packing.first tail⟩
  have N : Num input weight (fun q => q.N) := ⟨
    scale.mono (fun q => by unfold weight; omega), Packing.first read⟩
  have point : Num input weight (fun q => q.r.root.val) := ⟨
    scale.mono (fun q => by unfold weight; omega), Packing.second numerics⟩
  have leading : BitYMetadata.Signed input weight (fun q => q.r.ownLeading) := ⟨
    scale.mono (fun q => by unfold weight; omega), Packing.first numerics⟩
  have order : Encoded input weight (fun q => word q.r.modulus) := by
    obtain ⟨code, chars⟩ := BitTape.Supply.process (Packing.first rest) scale
      (fun q => by unfold weight; omega) (fun q a mem => (coefficient_size q a mem).trans (by unfold weight; omega))
    exact ⟨code,chars⟩
  exact (Encoded.serial field).block (Encoded.of_int (BitYMetadata.cast N))
    (Encoded.of_int (BitYMetadata.cast point)) order (Encoded.of_int leading)

theorem emitter : Emits input (fun _ => .nil) weight wire (fun _ => .nil) := by
  have context : Fast (fun q => T.pair (input q) .nil) weight input :=
    Packing.first Fast.input
  have output := Fast.bind id context encoded.fast
  exact output.pair (Fast.const .nil)

def block := Walk.once emitter.code

theorem exec (q : Request) (M : ℕ) (numerical : weight q ≤ M)
    (treeFits : TreeIO.width (input q) ≤ M) (positive : 0 < M) (serialized : (wire q).length ≤ M)
    (tail prior : List Cell) :
    block.Exec (Walk.place (segment (input q)++tail) .nil prior)
      (Walk.place tail .nil ((wire q).reverse++prior)) (Walk.unit emitter.code (emitter.fee M)) :=
  Walk.once_run (emitter.step q numerical treeFits positive positive serialized) tail prior

end ReachedResidentRecipeWireCm

#print axioms ReachedResidentRecipeWireCm.exec
