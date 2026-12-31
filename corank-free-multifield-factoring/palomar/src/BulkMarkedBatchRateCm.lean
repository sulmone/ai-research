/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedBatchJoinCm
public import BitTapeLookupPrice
public import BitYBackendRate
import all BitTapeLookupPrice
import all BitYBackendRate
import all BulkMarkedReportBatchCm

@[expose] public section

/-! Include the real per-report evaluation, the sequential bulk
sort, and the ticketed merge in the narrow band work budget. -/
noncomputable section
namespace BulkMarkedBatchRateCm

open BitTape BitYBackend
open BulkMarkedBatchJoinCm (entries)
open BulkMarkedRadixCm (rows)
open Filter

private theorem bytes (w b : ℕ) (xs : List BitTape.Row)
    (fit : ∀ x∈xs,x.2.length≤b) :
    (BitTape.input w xs).length≤xs.length*(w+b+3) := by
  induction xs with
  | nil => simp [BitTape.input,BitTape.block]
  | cons h t ih =>
    have bound := fit h List.mem_cons_self
    have tail := ih (fun x m=>fit x (List.mem_cons_of_mem _ m))
    simp only [BitTape.input,BitTape.block,List.flatMap_cons,List.length_append,
      BitTape.length_stage,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

theorem eventual_rate {X : ℕ → Type} {a : ℝ}
    (reports : ∀ N, X N → List BulkMarkedReportBatchCm.Report)
    (queries : ∀ N, X N → List BandShellRequestsCm.Label) {w b M : Cost X}
    (width : Rate 0 w) (data : Rate 0 b) (localRoom : Rate 0 M)
    (size : Rate a (fun N x=>(reports N x).length))
    (keys : Rate a (fun N x=>(entries (reports N x)).length))
    (demand : Rate a (fun N x=>(queries N x).length))
    (payload : ∀ᶠ N : ℕ in atTop, ∀ x,∀ e∈entries (reports N x),
      (TreeIO.word e.witness.tree).length≤b N x) :
    Rate a (fun N x=>BulkMarkedReportBatchCm.price (M N x) (reports N x).length+1+
      BulkMarkedRadixCm.price (w N x) (b N x) (entries (reports N x)) (queries N x)) := by
  let c (n : ℕ) := Rate.c (X:=X) n
  have emitted := Packing.Walk.price_rate BulkMarkedReportBatchCm.program localRoom size
  have one (k : ℕ) := (c k).widen size.sign
  have layout := keys.right ((width.add data).add (c 3))
  have count := (keys.add demand).add (one 1)
  have sort := (width.left (((c 3).left layout).add (one 3))).add (one 1)
  have merged := ((c 50).left count).right (((width.add data).add (c 2)).pow 2)
  apply (((emitted.add (one 1)).add sort).add (one 1) |>.add merged).mono
  filter_upwards [payload] with N fit
  intro x
  let es := entries (reports N x)
  have rowFit (r : BitTape.Row) (present : r∈rows es) : r.2.length≤b N x := by
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp present
    exact fit x e mem
  have lengths : (BitTape.input (w N x) (rows es)).length≤es.length*(w N x+b N x+3) := by
    simpa [rows] using bytes (w N x) (b N x) (rows es) rowFit
  have upper := Lookup.price_le (w N x) (b N x) (queries N x).length es.length
  rw [Nat.add_comm (queries N x).length es.length] at upper
  have sortBound := Nat.mul_le_mul_left (w N x) (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 lengths) 3)
  change BulkMarkedReportBatchCm.price (M N x) (reports N x).length+1+
      (w N x*(3*(BitTape.input (w N x) (rows es)).length+3)+1+1+
        Lookup.price (w N x) (b N x) (queries N x).length es.length) ≤
    BulkMarkedReportBatchCm.price (M N x) (reports N x).length+1+
      (w N x*(3*(es.length*(w N x+b N x+3))+3)+1)+1+
        50*(es.length+(queries N x).length+1)*(w N x+b N x+2)^2
  omega

end BulkMarkedBatchRateCm

#print axioms BulkMarkedBatchRateCm.eventual_rate
