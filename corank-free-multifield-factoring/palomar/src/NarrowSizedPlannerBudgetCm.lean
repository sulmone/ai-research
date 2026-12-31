/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSizedFieldPlanCm
public import NarrowAggregateFieldWidthCm
public import Batteries.Tactic.OpenPrivate
import all CompactIndexedSourceScanCm

@[expose] public section

/-! Pay each physical ordinal invoice at the aggregate archive and book
size, then sum once per reached field and once per reached source window. -/
noncomputable section
namespace NarrowSizedPlannerBudgetCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width tape)
open CompactSourceTemplateCm (Window)
open NarrowFieldPlanWalkCm (Outcome frame stream stepFee saveFee)
open CompactIndexedSourceScanCm (loadFee)
open CompactIndexedArchivePlanCm (indexWindow)
open private swap from CompactIndexedSourceScanCm

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 5700000

variable {X : ℕ → Type}

theorem load_rate (i : Cost X) (w : ∀ N,X N→Window)
    (ordinal : Rate 0 (fun N x=>(i N x).size)) (band : Rate 0 (fun N x=>width (w N x).tree)) :
    Rate 0 (fun N x=>loadFee (i N x) (w N x)) := by
  let c := Rate.c (X:=X)
  have numWidth : Rate 0 (fun N x=>width (num (i N x))) :=
    (((c 4).left ordinal).add (c 1)).mono (Eventually.of_forall fun N x=>Genus.width_num (i N x))
  have input : Rate 0 (fun N x=>width (.pair (w N x).tree (num (i N x)))) := by
    simpa only [TreeIO.pair_width] using (band.add numWidth).add (c 1)
  have output : Rate 0 (fun N x=>width (indexWindow (i N x) (w N x))) := by
    simpa only [indexWindow,TreeIO.pair_width] using (numWidth.add band).add (c 1)
  have compiled := NarrowAggregateFieldWidthCm.indexed_eval_rate swap
    (fun N x=>.pair (w N x).tree (num (i N x))) (fun N x=>indexWindow (i N x) (w N x))
    (fun _ _=>10) input output (c 10) (fun _ _=>false)
  rw [show (3:ℝ)*0=0 by norm_num] at compiled
  have copy := (((c 2).left numWidth).add ((c 2).left band)).add ((c 4).left output)
  exact ((copy.add compiled).add (c 13)).mono (Eventually.of_forall fun N x=>by unfold loadFee; omega)

private theorem sum_bound {A : Type} (rows : List A) (fee : A→ℕ) (bound : ℕ)
    (paid : ∀ r∈rows,fee r ≤ bound) : (rows.map fee).sum ≤ rows.length*bound := by
  induction rows with
  | nil=>simp
  | cons r tail ih=>
    have first := paid r List.mem_cons_self
    have after := ih (fun x h=>paid x (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add first after).trans_eq (Nat.add_comm _ _)

theorem plan_bound (w : Window) (rows : List Outcome) (read work result : ℕ)
    (reads : ∀ row∈rows,loadFee row.index w ≤ read)
    (paid : ∀ row∈rows,row.work ≤ work) (width : ∀ row∈rows,row.raw.length ≤ result) :
    NarrowFieldPlanWalkCm.price w rows ≤ rows.length*(read+work+2*result+30)+3 := by
  have steps := sum_bound rows (fun row=>stepFee w row+2) (read+work+result+24) (by
    intro row seen
    have a := reads row seen
    have b := paid row seen
    have c := width row seen
    have flag : (Compact.bin row.ready.toNat).length≤1 := by cases row.ready <;> decide
    have saved : saveFee row ≤ row.raw.length+4 := by unfold saveFee; split <;> omega
    unfold stepFee
    omega)
  have frames := sum_bound rows (fun row=>(frame row).length) (result+1) (by
    intro row seen
    have c := width row seen
    cases yes : row.ready <;> simp [frame,yes] <;> omega)
  have length : (stream rows).length ≤ rows.length*(result+1) := by
    simpa only [stream,List.length_flatMap] using frames
  unfold NarrowFieldPlanWalkCm.price
  have expand : rows.length*(read+work+2*result+30)=
      rows.length*(read+work+result+24)+rows.length*(result+1)+5*rows.length := by ring
  rw [expand]
  omega

theorem plan_rate {η : ℝ} (w : ∀ N,X N→Window) (rows : ∀ N,X N→List Outcome) (read work result : Cost X)
    (count : Rate η (fun N x=>(rows N x).length)) (reader : Rate 0 read)
    (project : Rate (3*η) work) (frame : Rate 0 result)
    (actual : ∀ᶠ N : ℕ in atTop,∀ x,∀ row∈rows N x,
      loadFee row.index (w N x) ≤ read N x ∧ row.work ≤ work N x ∧ row.raw.length ≤ result N x) :
    Rate (4*η) (fun N x=>NarrowFieldPlanWalkCm.price (w N x) (rows N x)) := by
  have nonnegative : 0≤3*η := by positivity [count.sign]
  have each := (((reader.widen nonnegative).add project).add (((Rate.c 2).left frame).widen nonnegative)).add
    ((Rate.c 30).widen nonnegative)
  have total := (count.mul each).add ((Rate.c 3).widen (add_nonneg count.sign nonnegative))
  rw [show η+3*η=4*η by ring] at total
  exact total.mono (actual.mono fun N bounded x=>plan_bound (w N x) (rows N x) _ _ _
    (fun r m=>(bounded x r m).1) (fun r m=>(bounded x r m).2.1) (fun r m=>(bounded x r m).2.2))

theorem room {B η : ℝ} (close : Coppersmith.b_copp<B) (pool : η ≤ Coppersmith.eta_copp) : B+4*η<2*B := by
  have small : Coppersmith.eta_copp≤13/100 := by
    linarith only [Coppersmith.eta_add_a,Coppersmith.a_copp_bounds.1,Coppersmith.b_copp_bounds.2]
  linarith only [close,pool,small,Coppersmith.b_copp_bounds.1]

end NarrowSizedPlannerBudgetCm

#print axioms NarrowSizedPlannerBudgetCm.plan_bound
#print axioms NarrowSizedPlannerBudgetCm.plan_rate
#print axioms NarrowSizedPlannerBudgetCm.room
