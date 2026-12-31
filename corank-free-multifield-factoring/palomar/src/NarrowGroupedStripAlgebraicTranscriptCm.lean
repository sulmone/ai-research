/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripCarriersCm

@[expose] public section

/-! Project the reached algebraic reader on each exact census point.
The field trace uses the same consumed bits and the actual accepted
algebraic report. -/
noncomputable section
namespace NarrowGroupedStripAlgebraicTranscriptCm

open BitTape BitXCode
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field FieldTrace reply)

set_option maxRecDepth 28500
set_option maxHeartbeats 4400000

def job {N : ℕ} {e : T} {R : Request N} (f : Field e R) (r : Carrier R) : BandScreenCm.Request :=
  ⟨f.request.params.fast,N,f.request.params.base,f.request.params.Y,
    BitPrivateInternalInput.norm f.request.F (f.request.job r.ordinal).v⟩

def accepted {N : ℕ} {e : T} {R : Request N} (f : Field e R) (r : Carrier R) (a : Report) :=
  BitPrivatePointInput.acceptTest (job f r).cutoff (job f r).cofactor a.factors

theorem screen {N : ℕ} {e : T} {R : Request N} (f : Field e R) (r : Carrier R)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a : Report) {used left : List Bool}
    (read : BitYSource.read rh grh (job f r).fast N (job f r).base (job f r).cutoff
      (job f r).cofactor (used++left)=some (a,left)) :
    BandScreenCm.block.Exec
      (state (BandCandidateCm.splitJobs false f.request (f.request.job r.ordinal).v).right true)
      (state (BandCandidateArchiveCm.reply (accepted f r a) a) false) used
      (BandScreenCm.price (job f r) a) := by
  obtain ⟨actual,eq,ran⟩ := BandScreenCm.reached rh grh (job f r) read
  have same : used=actual := List.append_cancel_right eq
  subst actual
  exact ran

inductive Scan {N : ℕ} {e : T} {R : Request N} (f : Field e R)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    List (Carrier R)→List T→Stream→List Bool→Prop
  | done (w : Stream) : Scan f rh grh [] [] w []
  | next {r : Carrier R} {rs : List (Carrier R)} {ys : List T} {a : Report}
      {w : Stream} {used left after : List Bool}
      (read : BitYSource.read rh grh (job f r).fast N (job f r).base (job f r).cutoff
        (job f r).cofactor (used++left)=some (a,left))
      (cover : Draw.Covers w 0 used)
      (tail : Scan f rh grh rs ys (Fair.drop used.length w) after) :
      Scan f rh grh (r::rs) (reply f r (accepted f r a) a::ys) w (used++after)

theorem project {N : ℕ} {e : T} {R : Request N} {f : Field e R}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {rs : List (Carrier R)} {ys : List T} {w : Stream} {bits : List Bool}
    (reached : Scan f rh grh rs ys w bits) : FieldTrace f rs ys w bits := by
  induction reached with
  | done w => exact .done w
  | next read cover tail ih =>
    exact .next (screen f _ rh grh _ read) cover ih

theorem positive {N : ℕ} {e : T} {R : Request N} {f : Field e R}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {rs : List (Carrier R)} {ys : List T} {w : Stream} {bits : List Bool}
    (reached : Scan f rh grh rs ys w bits) {y : T} (seen : y∈ys) (kept : y≠.nil) :
    ∃ r∈rs,∃ a : Report, y=reply f r true a ∧
      FifthPrintedGateWiring.accepts (job f r).cutoff (job f r).cofactor a.factors := by
  induction reached with
  | done => cases seen
  | @next r rs ys a w used left after read cover tail ih =>
    rcases List.mem_cons.mp seen with here|later
    · subst y
      cases h : accepted f r a with
      | false => exact (kept (by simp [reply,h])).elim
      | true =>
        exact ⟨r,List.mem_cons_self,a,rfl,
          (BitPrivatePointInput.accept_test rh grh _ _ _).mp h⟩
    · obtain ⟨s,hs,a,eq,safe⟩ := ih later
      exact ⟨s,List.mem_cons_of_mem _ hs,a,eq,safe⟩

end NarrowGroupedStripAlgebraicTranscriptCm

#print axioms NarrowGroupedStripAlgebraicTranscriptCm.project
#print axioms NarrowGroupedStripAlgebraicTranscriptCm.positive
