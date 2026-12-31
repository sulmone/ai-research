/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AlignedItineraryCm
public import Batteries.Tactic.OpenPrivate
import all LedgerSelectedRowsCm

@[expose] public section

noncomputable section

namespace Wave3GCRTItineraryVolumeClock

open BitTape
open BitTape.Order.Stream (words)
open scoped Classical BigOperators

open private LedgerSelectedRowsCm.framed_cons from LedgerSelectedRowsCm

set_option maxRecDepth 26000
set_option maxHeartbeats 5500000

def cells (rows : List (List Cell)) := (rows.map List.length).sum

theorem payload_length (xs : List Cell) : (MaterializedLedgerDecode.encodePayload xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | bit b =>
      cases b <;> simp [MaterializedLedgerDecode.encodePayload,MaterializedLedgerDecode.encodeCell] at ih ⊢ <;> omega
    | mark | sep | last =>
      simp [MaterializedLedgerDecode.encodePayload,MaterializedLedgerDecode.encodeCell] at ih ⊢
      omega

theorem framed_length (rows : List (List Cell)) :
    (LedgerSelectedRowsCm.framed rows).length=3*cells rows+3*rows.length := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    rw [LedgerSelectedRowsCm.framed_cons]
    simp only [List.length_cons,List.length_append,List.length_map,bits,payload_length,ih,cells,List.map_cons,List.sum_cons]
    omega

theorem output_price (rows : List (List Cell)) :
    LedgerSelectedRowsCm.price rows=6*cells rows+6*rows.length+2 := by
  have terms : (rows.map (fun row=>(MaterializedLedgerDecode.encodePayload row).length+3)).sum =
      3*cells rows+3*rows.length := by
    induction rows with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons,List.sum_cons,payload_length,List.length_cons,cells] at ih ⊢
      omega
  rw [LedgerSelectedRowsCm.price,terms,framed_length]
  omega

theorem decode_price (rows : List (List Cell)) :
    MaterializedLedgerDecode.steps 0 (rows.map (fun cs=>(0,cs)))=4*cells rows+4*rows.length+2 := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons,MaterializedLedgerDecode.steps,ih]
    simp only [cells,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem source_length (rows : List (List Cell)) :
    (LedgerSelectedRowsCm.source rows).length=3*cells rows+2*rows.length := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp only [LedgerSelectedRowsCm.source,Pick.archive,List.flatMap_cons,Pick.record,
      Pick.header,ScaleRun.maskRow,List.length_append,List.length_cons,List.length_nil,
      bits,List.length_map,payload_length,cells,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem selection_price (w : ℕ) (rows : List (List Cell)) (reply : Pick.Answer) :
    LedgerSelectedRowsCm.selectionPrice w rows reply =
      2*((reply.getD []).length*(w+4))+2*(reply.getD []).length+5*rows.length+
        5*(LedgerSelectedRowsCm.source rows).length+
        6*cells (LedgerSelectedRowsCm.chosen rows reply)+6*(LedgerSelectedRowsCm.chosen rows reply).length+11 := by
  rw [LedgerSelectedRowsCm.selectionPrice,Pick.Filter.price,output_price]
  omega

theorem selected_cells {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (j : AlignedItineraryCm.Job N rows reply) :
    cells (LedgerSelectedRowsCm.chosen j.view reply)=(words j.packet.factors).length := by
  have authored := congrArg List.length j.coefficients
  rw [List.flatMap_def,List.map_id,List.length_flatten] at authored
  rw [AlignedItineraryCm.Job.view,MultiFieldAlignmentCm.chosen_coefficients,cells]
  exact authored

theorem selected_rows {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (j : AlignedItineraryCm.Job N rows reply) :
    (LedgerSelectedRowsCm.chosen j.view reply).length=(Pick.chosen rows (reply.getD [])).length := by
  rw [AlignedItineraryCm.Job.view,MultiFieldAlignmentCm.chosen_coefficients,List.length_map]

def rowFee (w rowCount chosenCount : ℕ) (reply : Pick.Answer) : ℕ :=
    2*((reply.getD []).length*(w+4))+2*(reply.getD []).length+5*rowCount+10*chosenCount+
      3*(Validate.binary w reply).length+34

/-- The actual itinerary lap is linear in its serialized view, selected
factor words and field header. The fixed row/reply scan is paid once per
field, including the two loop steps. -/
theorem lap_exact {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (j : AlignedItineraryCm.Job N rows reply) (w : ℕ) :
    j.fee w+2=
      rowFee w rows.length (Pick.chosen rows (reply.getD [])).length reply+
        7*j.data.length+2*j.packet.prefix.length+11*(words j.packet.factors).length := by
  have length : j.view.length=rows.length := List.length_map _
  unfold AlignedItineraryCm.Job.fee
  dsimp only
  rw [selection_price,decode_price,selected_cells,selected_rows,length]
  change _=
    rowFee w rows.length (Pick.chosen rows (reply.getD [])).length reply+
      7*(LedgerSelectedRowsCm.source j.view).length+2*j.packet.prefix.length+11*(words j.packet.factors).length
  unfold rowFee
  simp only [AlignedItineraryCm.Job.data]
  omega

/-- Sum the actual serialized volumes rather than multiplying a
worst-field packet product by the number of fields. -/
theorem itinerary_exact {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (w : ℕ) :
    AlignedItineraryCm.price w jobs =
      jobs.length*rowFee w rows.length (Pick.chosen rows (reply.getD [])).length reply+
        7*(jobs.map (fun j=>j.data.length)).sum+
        2*(jobs.map (fun j=>j.packet.prefix.length)).sum+
        11*(jobs.map (fun j=>(words j.packet.factors).length)).sum+1 := by
  unfold AlignedItineraryCm.price
  induction jobs with
  | nil => simp
  | cons j rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,lap_exact] at ih ⊢
    rw [Nat.add_mul,Nat.one_mul]
    omega

end Wave3GCRTItineraryVolumeClock

#print axioms Wave3GCRTItineraryVolumeClock.source_length
#print axioms Wave3GCRTItineraryVolumeClock.lap_exact
#print axioms Wave3GCRTItineraryVolumeClock.itinerary_exact
