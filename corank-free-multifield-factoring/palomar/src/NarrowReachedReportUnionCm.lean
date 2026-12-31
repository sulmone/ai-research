/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAlgebraicReaderReachedCm
public import NarrowReportMissCm

@[expose] public section

/-! Pay only demanded smooth reports in the exact field reader. The
same fair word supplies all report records via their unused suffixes. -/
noncomputable section
namespace NarrowReachedReportUnionCm

open BitTape BitXCode Filter
open FairStoppedSuffix (Reader)
open FairCursorLaw (mapped map_mean)
open NarrowCensusFieldsScreenCm (Carrier Field reply)
open NarrowGroupedStripAlgebraicTranscriptCm (job accepted)
open NarrowAlgebraicReaderReachedCm (reader field allFields)
open FifthPrintedGateWiring (Report accepts)
open BitYSource.Rank (Request)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 6500000

private theorem mean_mono {A : Type} (read : Reader A) (f g : A→ℝ)
    (le : ∀ a,f a ≤ g a) : read.mean f ≤ read.mean g := by
  induction read with
  | done a => exact le a
  | draw l r ihl ihr =>
    change (l.mean f+r.mean f)/2≤(l.mean g+r.mean g)/2
    linarith only [ihl,ihr]

def flag (on : Bool) (row : T) : Bool := on && decide (row=.nil)

def anyRow : List Bool→List T→Bool
  | need::needs,row::rows => flag need row || anyRow needs rows
  | _,_ => false

def anyField : List (List Bool)→List (List T)→Bool
  | need::needs,rows::rest => anyRow need rows || anyField needs rest
  | _,_ => false

def debit (miss : Bool) : ℝ := if miss then 1 else 0

private theorem debit_or (a b : Bool) : debit (a||b) ≤ debit a+debit b := by
  cases a <;> cases b <;> norm_num [debit]

variable {N : ℕ} {entry : T} {R : Request N}

theorem field_bill (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (f : Field entry R) (rs : List (Carrier R)) (need : Carrier R→Bool) (δ : ℝ)
    (report : ∀ x∈rs,need x=true →
      (reader rh grh (job f x)).mean (fun a=>debit (flag true (reply f x (accepted f x a) a)))≤δ) :
    (field rh grh f rs).mean (fun ys=>debit (anyRow (rs.map need) ys))≤(rs.countP need:ℝ)*δ := by
  induction rs with
  | nil => simp [field,anyRow,debit,Reader.mean]
  | cons x xs ih =>
    let hd := reader rh grh (job f x)
    let rest := field rh grh f xs
    have later := ih (fun r h=>report r (List.mem_cons_of_mem _ h))
    have first : hd.mean (fun a=>debit (flag (need x) (reply f x (accepted f x a) a)))≤
        (if need x then δ else 0) := by
      cases picked : need x with
      | false => simp [picked,flag,debit,Reader.mean_const]
      | true => simpa [picked] using report x List.mem_cons_self picked
    have sum : (field rh grh f (x::xs)).mean (fun ys=>debit (anyRow ((x::xs).map need) ys))≤
        (if need x then δ else 0)+(xs.countP need:ℝ)*δ := by
      rw [field,Reader.mean_bind]
      have perOutcome (a : Report) :
          (mapped rest (reply f x (accepted f x a) a::·)).mean
            (fun ys=>debit (anyRow ((x::xs).map need) ys))≤
              debit (flag (need x) (reply f x (accepted f x a) a))+(xs.countP need:ℝ)*δ := by
        rw [map_mean]
        let front := flag (need x) (reply f x (accepted f x a) a)
        change rest.mean (fun ys=>debit (front||anyRow (xs.map need) ys)) ≤ _
        have combined := mean_mono rest _ _ (fun ys=>debit_or front (anyRow (xs.map need) ys))
        rw [Reader.mean_add,Reader.mean_const] at combined
        exact combined.trans (add_le_add le_rfl later)
      have charged := mean_mono hd _ _ perOutcome
      rw [Reader.mean_add,Reader.mean_const] at charged
      exact charged.trans (add_le_add first le_rfl)
    cases picked : need x <;> simpa [picked,add_mul,add_comm] using sum

def tickets (rs : List (Carrier R)) (fs : List (Field entry R))
    (need : Field entry R→Carrier R→Bool) : ℕ :=
  (fs.map (fun f=>rs.countP (need f))).sum

theorem group_bill (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rs : List (Carrier R)) (fs : List (Field entry R)) (need : Field entry R→Carrier R→Bool) (δ : ℝ)
    (report : ∀ f∈fs,∀ x∈rs,need f x=true →
      (reader rh grh (job f x)).mean (fun a=>debit (flag true (reply f x (accepted f x a) a)))≤δ) :
    (allFields rh grh rs fs).mean
      (fun ys=>debit (anyField (fs.map (fun f=>rs.map (need f))) ys))≤(tickets rs fs need:ℝ)*δ := by
  induction fs with
  | nil => simp [allFields,anyField,debit,tickets,Reader.mean]
  | cons f fs ih =>
    let hd := field rh grh f rs
    let rest := allFields rh grh rs fs
    have earlier := field_bill rh grh f rs (need f) δ (report f List.mem_cons_self)
    have later := ih (fun g hg=>report g (List.mem_cons_of_mem _ hg))
    rw [allFields,Reader.mean_bind]
    have row (row : List T) :
        (mapped rest (row::·)).mean (fun ys=>debit (anyField ((f::fs).map (fun f=>rs.map (need f))) ys))≤
          debit (anyRow (rs.map (need f)) row)+(tickets rs fs need:ℝ)*δ := by
      rw [map_mean]
      let first := anyRow (rs.map (need f)) row
      change rest.mean (fun ys=>debit (first||anyField (fs.map (fun f=>rs.map (need f))) ys)) ≤ _
      have combined := mean_mono rest _ _ (fun ys=>debit_or first (anyField (fs.map (fun f=>rs.map (need f))) ys))
      rw [Reader.mean_add,Reader.mean_const] at combined
      exact combined.trans (add_le_add le_rfl later)
    have charged := mean_mono hd _ _ row
    rw [Reader.mean_add,Reader.mean_const] at charged
    have total := charged.trans (add_le_add earlier le_rfl)
    simpa only [tickets,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] using total

theorem ordinary_group (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : GuardedCantorRecognition.PublishedFibres) :
    ∀ᶠ y : ℕ in atTop,∀ {N : ℕ} {entry : T} {R : Request N}
      (rs : List (Carrier R)) (fs : List (Field entry R)) (need : Field entry R→Carrier R→Bool),
      (∀ f∈fs,∀ x∈rs,need f x=true →
        (job f x).fast=false ∧ (job f x).cutoff=y ∧
        0<(job f x).cofactor ∧ (job f x).cofactor ≤ N^3 ∧ SmoothIntervals.smooth y (job f x).cofactor) →
      (allFields rh grh rs fs).mean
        (fun ys=>debit (anyField (fs.map (fun f=>rs.map (need f))) ys))≤
        (tickets rs fs need:ℝ)*((6*(N.size:ℝ))/(2:ℝ)^(128*N.size)) := by
  filter_upwards [NarrowReportMissCm.uniform rh grh lpp] with y stock
  intro N entry R rs fs need bounds
  apply group_bill
  intro f hf x hx picked
  obtain ⟨ordinary,cut,positive,cube,smooth⟩ := bounds f hf x hx picked
  have forReport (a : Report) :
      debit (flag true (reply f x (accepted f x a) a))=
        NarrowReportMissCm.missed y (job f x).cofactor a := by
    unfold accepted
    rw [cut]
    by_cases valid : accepts y (job f x).cofactor a.factors
    · have yes := (BitPrivatePointInput.accept_test rh grh _ _ _).mpr valid
      simp [yes,valid,flag,reply,debit,NarrowReportMissCm.missed,BandCandidateArchiveCm.row]
    · have no : BitPrivatePointInput.acceptTest y (job f x).cofactor a.factors=false :=
        Bool.eq_false_iff.mpr (fun pass=>valid ((BitPrivatePointInput.accept_test rh grh _ _ _).mp pass))
      simp [no,valid,flag,reply,debit,NarrowReportMissCm.missed]
  simp_rw [forReport]
  rw [reader]
  simp only [ordinary,Bool.false_eq_true,ite_false,cut]
  exact stock N (job f x).cofactor positive cube smooth

end NarrowReachedReportUnionCm

#print axioms NarrowReachedReportUnionCm.field_bill
#print axioms NarrowReachedReportUnionCm.group_bill
#print axioms NarrowReachedReportUnionCm.ordinary_group
