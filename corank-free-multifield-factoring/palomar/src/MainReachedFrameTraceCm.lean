module

public import RelaxedAnchorWitnessCm
public import BitYSourceTrialData
public import Batteries.Tactic.OpenPrivate
import all RelaxedAnchorWitnessCm
import all BitYSourceTrialData

@[expose] public section

/-! The ordinary Main request retains its actual strip point, checked
cofactor reports, and the words of the reached ordered children. -/
noncomputable section
namespace MainReachedFrameTraceCm

open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open FieldIncidences (Point)
open FifthPrintedGateWiring (rawChecks accepts)
open FifthRecursiveSourceTransaction (Result)
open BitYSource.Rank (Request)
open BitYSource.Point (Task)
open SmallFactorStreamedTrials (Input thenRead)
open RelaxedAnchorWitnessCm (ChildRows)
open private TaskWitness task_row bounded_row from RelaxedAnchorWitnessCm

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

variable {N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

abbrev Factors := SmallPart.Factors

def Trace (r : Request N) (marked : Bool) (word : Word) : Prop :=
  ∃ (i : ℕ) (v : Point) (rat alg : Factors) (children : List Word),
    PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i=some v ∧
    let task := r.task marked v
    rawChecks v ∧ accepts r.params.y task.a rat ∧ accepts r.params.Y task.b alg ∧
    word = ⟨r.params.p,v,rat,if marked then (r.params.p,1)::alg else alg⟩::children.flatten ∧
    ChildRows (fun q => r.params.child q (FifthSourceIncidence.pointSlope q v))
      (ordered r.params.base r.params.bad alg) children

private theorem task_trace (t : Task N) (marked : Bool) {coins tail : List Bool}
    {z : Result N Unit} {word : Word} (hit : t.play rh grh marked coins = some (z,tail)) (row : z.outcome=.row word) :
    ∃ rat alg children, rawChecks t.v ∧ accepts t.y t.a rat ∧ accepts t.Y t.b alg ∧
      word = ⟨t.p,t.v,rat,if marked then (t.p,1)::alg else alg⟩::children.flatten ∧
      ChildRows (fun q => t.child q (FifthSourceIncidence.pointSlope q t.v)) (ordered t.base t.bad alg) children := by
  cases marked with
  | false =>
    obtain ⟨rat,alg,children,raw,ratOk,algOk,shape,child⟩ := task_row hit row
    exact ⟨rat,alg,children,raw,ratOk,algOk,shape,child⟩
  | true =>
    have applied : t.play rh grh true coins = (t.play rh grh false coins).map
        (fun z => (ReachedInternalLiveDraft.internalize z.1,z.2)) := rfl
    rw [applied] at hit
    rcases reached : t.play rh grh false coins with _ | ⟨raw,unused⟩ <;> rw [reached] at hit
    · cases hit
    cases hit
    cases outcome : raw.outcome with
    | failed => simp [ReachedInternalLiveDraft.internalize,ReachedInternalLiveDraft.restore,outcome] at row
    | factor d proper => simp [ReachedInternalLiveDraft.internalize,ReachedInternalLiveDraft.restore,outcome] at row
    | row W =>
      obtain ⟨rat,alg,children,checks,ratOk,algOk,shape,child⟩ := task_row reached outcome
      change ReachedInternalLiveDraft.restore raw.outcome = .row word at row
      rw [outcome,shape] at row
      exact ⟨rat,alg,children,checks,ratOk,algOk,(Outcome.row.inj row).symm,child⟩

private theorem trial (r : Request N) (marked : Bool) {coins tail : List Bool} {z : Result N Unit} {word : Word}
    (hit : r.trial rh grh marked coins = some (z,tail)) (row : z.outcome=.row word) : Trace r marked word := by
  unfold Request.trial BitPrivateRankInput.rankThen thenRead at hit
  rcases read : BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope coins with _ | ⟨i,rest⟩ <;>
    rw [read] at hit
  · cases hit
  unfold Request.after at hit
  dsimp only at hit
  rcases decoded : PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i with _ | v <;> rw [decoded] at hit
  · cases hit
    cases row
  obtain ⟨rat,alg,children,checks,ratOk,algOk,shape,child⟩ := task_trace (r.task marked v) marked hit row
  exact ⟨i,v,rat,alg,children,decoded,checks,ratOk,algOk,shape,child⟩

theorem frame (r : Request N) (marked : Bool) (raw alg candidates : ℕ) {coins tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg candidates coins=some (.row word,tail)) :
    Trace r marked word :=
  bounded_row (fun h e => trial r marked h e) raw alg candidates hit

end MainReachedFrameTraceCm

#print axioms MainReachedFrameTraceCm.frame
