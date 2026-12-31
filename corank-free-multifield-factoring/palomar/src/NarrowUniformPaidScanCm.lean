/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowUniformCarrierRateCm
public import NarrowGroupedStripBatchCm

@[expose] public section

/-! Replay the actual algebraic reads against the same retained rational
carriers, charge their exact callbacks, and sum over the real field list. -/
noncomputable section
namespace NarrowUniformPaidScanCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open TreeIO (width)
open NarrowGroupedStripAlgebraicTranscriptCm (job accepted)
open NarrowCensusFieldsScreenCm (Carrier Field)
open NarrowActualCensusChargesCm (FieldsPaid perField)
open NarrowUniformCarrierFareCm (fare)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6300000

variable {N : ℕ} {entry : T} {R : Request N} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

def FieldRoom (L : ℕ) (f : Field entry R) :=
  f.limit ≤ L ∧ f.request.params.base ≤ rationalCutoff N ∧ f.request.params.Y ≤ rationalCutoff N

theorem charged {f : Field entry R} {L C : ℕ} {rs : List (Carrier R)} {ys : List T}
    {w : Stream} {bits : List Bool} (field : FieldRoom L f)
    (widths : ∀ r∈rs,width r.tree ≤ C)
    (reached : NarrowGroupedStripAlgebraicTranscriptCm.Scan f rh grh rs ys w bits) :
    NarrowAlgebraicScanPaidCm.Scan f rh grh (fare entry N L C) rs ys w bits := by
  induction reached with
  | done w => exact .done w
  | @next r rs ys a w used left after read covered tail ih =>
    have proper := BitYSource.Point.report_ok rh grh (job f r).fast N (job f r).base
      (job f r).cutoff (job f r).cofactor a (used++left) left read
    have localFee := NarrowUniformCarrierFareCm.carrier_fee f r a C
      (widths r List.mem_cons_self) proper field.2.1 field.2.2
    have common := localFee.trans (NarrowUniformCarrierFareCm.fare_mono entry N field.1 le_rfl)
    exact .next read covered common (ih (fun x h=>widths x (List.mem_cons_of_mem _ h)))

abbrev Batch (entry : T) (R : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (retained : List (Carrier R)) :=
  NarrowGroupedStripBatchCm.Read entry R retained rh grh

theorem fields {rs : List (Carrier R)} {fs : List (Field entry R)} {ys : List (List T)}
    {w : Stream} {bits : List Bool} {L C : ℕ} (room : ∀ f∈fs,FieldRoom L f)
    (widths : ∀ r∈rs,width r.tree ≤ C)
    (observed : Batch entry R rh grh rs fs ys w bits) :
    ∃ work,∃ reached : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry)
      (rs.map Carrier.tree) (fs.map Field.template) ys w bits work,
      FieldsPaid (ReachedBandCarrierScreenCm.block entry) (rs.map Carrier.tree) L (fare entry N L C) reached := by
  induction observed with
  | done w => exact ⟨0,.done w,.done w⟩
  | @next f fs ys rest w used later pass tail ih =>
    have field := room f List.mem_cons_self
    obtain ⟨work,reached,paid⟩ :=
      NarrowAlgebraicScanPaidCm.project (charged field widths pass)
    obtain ⟨laterWork,suffix,laterPaid⟩ := ih (fun a h=>room a (List.mem_cons_of_mem _ h))
    have fits : width f.template ≤ L := f.ready.2.1.trans field.1
    exact ⟨_,.next reached suffix,.next fits paid laterPaid⟩

theorem capped {rs : List (Carrier R)} {fs : List (Field entry R)} {ys : List (List T)}
    {w : Stream} {bits : List Bool} {L C cap : ℕ} (room : ∀ f∈fs,FieldRoom L f)
    (widths : ∀ r∈rs,width r.tree ≤ C) (count : rs.length ≤ cap)
    (observed : Batch entry R rh grh rs fs ys w bits) :
    ∃ work,NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry)
      (rs.map Carrier.tree) (fs.map Field.template) ys w bits work ∧
      work ≤ fs.length*perField cap C L (fare entry N L C) := by
  obtain ⟨work,reached,paid⟩ := fields room widths observed
  have stored : ∀ x∈rs.map Carrier.tree,width x ≤ C := by
    intro x found
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp found
    exact widths r hr
  have billed := NarrowActualCensusChargesCm.fields stored paid
  simp only [List.length_map] at billed
  refine ⟨work,reached,billed.trans (Nat.mul_le_mul_left fs.length ?_)⟩
  unfold perField
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _) _

end NarrowUniformPaidScanCm

#print axioms NarrowUniformPaidScanCm.charged
#print axioms NarrowUniformPaidScanCm.capped
