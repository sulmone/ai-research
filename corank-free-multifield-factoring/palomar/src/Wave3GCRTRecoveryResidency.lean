/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTRecoveryPacketClock
public import Wave3GCRTItineraryVolumeClock

@[expose] public section

noncomputable section

namespace Wave3GCRTRecoveryResidency

open BitTape
open MainInternalRequestLoop (Atom)
open Wave3GCRTItineraryVolumeClock (cells source_length)
open scoped Classical BigOperators

set_option maxRecDepth 27000
set_option maxHeartbeats 4800000

private theorem sum_add {X : Type} (xs : List X) (a b : X  →  ℕ) :
    (xs.map (fun x=>a x+b x)).sum=(xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ac_rfl

private theorem sum_scale {X : Type} (xs : List X) (a : X  →  ℕ) (k : ℕ) :
    (xs.map (fun x=>k*a x)).sum=k*(xs.map a).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.mul_add]

private theorem sum_fixed {X : Type} (xs : List X) (k : ℕ) :
    (xs.map (fun _=>k)).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem sum_exchange {R F : Type} (rows : List R) (fields : List F) (a : R  →  F  →  ℕ) :
    (fields.map (fun j=>(rows.map (fun r=>a r j)).sum)).sum=
      (rows.map (fun r=>(fields.map (a r)).sum)).sum := by
  induction rows with
  | nil => simp
  | cons r tail ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [sum_add,ih]

/-- The repeated per-field table scan contains exactly the realized
coefficient cells plus two framing cells per physical row per field. -/
theorem actual_view_volume {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) :
    (jobs.map (fun j=>j.data.length)).sum =
      3*(rows.map (fun r=>(jobs.map (fun j=>(r.coefficients j.field).length)).sum)).sum+
      2*rows.length*jobs.length := by
  have one (j : AlignedItineraryCm.Job N rows reply) :
      j.data.length=3*(rows.map (fun r=>(r.coefficients j.field).length)).sum+2*rows.length := by
    unfold AlignedItineraryCm.Job.data
    rw [source_length]
    simp only [cells,AlignedItineraryCm.Job.view,MultiFieldAlignmentCm.coefficientRows,
      List.map_map,Function.comp_def,List.length_map]
  rw [List.map_congr_left (fun j _=>one j),sum_add,sum_scale,sum_fixed,sum_exchange]
  rw [Nat.mul_comm jobs.length]

/-- The packet factor count is exactly the number of selected original
atom occurrences. The sum counts them once across all actual field jobs. -/
theorem actual_atom_volume {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (budget : ℕ)
    (point : AlignedItineraryCm.Job N rows reply  →  ZMod N)
    (atoms : MultiFieldAlignmentCm.Row  →  AlignedItineraryCm.Job N rows reply  →  List Atom)
    (linked : ∀ j∈jobs,Wave3GCRTFieldPacketLink.Link budget j.packet (point j)
      ((SelectedRationalRootsCm.chosen rows reply).flatMap (fun r=>atoms r j))) :
    (jobs.map (fun j=>j.packet.factors.length)).sum =
      ((SelectedRationalRootsCm.chosen rows reply).map
        (fun r=>(jobs.map (fun j=>(atoms r j).length)).sum)).sum := by
  have each (j : AlignedItineraryCm.Job N rows reply) (mem : j∈jobs) :
      j.packet.factors.length =
        ((SelectedRationalRootsCm.chosen rows reply).map (fun r=>(atoms r j).length)).sum := by
    rw [(linked j mem).numerator_words,BitPublicBackendClock.atoms_value,List.length_map,
      List.flatMap_def,List.length_flatten,List.map_map]
    rfl
  rw [List.map_congr_left each,sum_exchange]

/-- A per-retained-row occurrence envelope bounds total atom volume in the
reached quadratic packet sum. It need not bound every field separately. -/
theorem actual_atom_bound {N : ℕ} {rows : List MultiFieldAlignmentCm.Row} {reply : Pick.Answer}
    (jobs : List (AlignedItineraryCm.Job N rows reply)) (budget bound : ℕ)
    (point : AlignedItineraryCm.Job N rows reply  →  ZMod N)
    (atoms : MultiFieldAlignmentCm.Row  →  AlignedItineraryCm.Job N rows reply  →  List Atom)
    (linked : ∀ j∈jobs,Wave3GCRTFieldPacketLink.Link budget j.packet (point j)
      ((SelectedRationalRootsCm.chosen rows reply).flatMap (fun r=>atoms r j)))
    (resident : ∀ r∈SelectedRationalRootsCm.chosen rows reply,
      (jobs.map (fun j=>(atoms r j).length)).sum ≤ bound) :
    (jobs.map (fun j=>j.packet.factors.length)).sum  ≤ 
      (SelectedRationalRootsCm.chosen rows reply).length*bound := by
  rw [actual_atom_volume jobs budget point atoms linked]
  let ys := SelectedRationalRootsCm.chosen rows reply
  have priced (xs : List MultiFieldAlignmentCm.Row)
      (paid : ∀ r∈xs,(jobs.map (fun j=>(atoms r j).length)).sum ≤ bound) :
      (xs.map (fun r=>(jobs.map (fun j=>(atoms r j).length)).sum)).sum ≤ xs.length*bound := by
    induction xs with
    | nil => simp
    | cons r tail ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have a := paid r List.mem_cons_self
      have b := ih (fun x h=>paid x (List.mem_cons_of_mem _ h))
      omega
  exact priced ys resident

end Wave3GCRTRecoveryResidency

#print axioms Wave3GCRTRecoveryResidency.actual_view_volume
#print axioms Wave3GCRTRecoveryResidency.actual_atom_volume
#print axioms Wave3GCRTRecoveryResidency.actual_atom_bound
