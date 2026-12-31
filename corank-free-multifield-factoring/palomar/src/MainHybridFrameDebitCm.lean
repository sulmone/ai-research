/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridFairReaderCm
public import RoutedSourceTransactionBounds
import all RoutedSourceTransactionBounds

@[expose] public section

/-! The same live marked Main frame pays the separate raw, algebraic
and candidate quotas once its finite clean carriers and gate laws hold. -/
noncomputable section
namespace MainHybridFrameDebitCm

open Finset FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open FifthOwnRawSearch (rankSpace)
open FifthPrintedStoppedSource (rawFromInverse)
open RoutedSourceTransaction (Code RankBlock SearchTape GateBounds algebraicCap candidateCap)
open ReachedProductMeanDraft (avg)
open AuxiliaryExecutedCounters (charge)
open MainInternalDepthFirst (budgetScale)
open FieldIncidences (Point)
open MainHybridFairReaderCm (frame once)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 5200000

variable {N : ℕ}

def failed (o : Outcome N Word) : ℝ := if o.failedFlag then 1 else 0

def mark (marked : Bool) (z : Result N Unit) :=
  if marked then ReachedInternalLiveDraft.internalize z else z

private theorem mark_charge (marked : Bool) (z : Result N Unit) : charge (mark marked z)=charge z := by
  cases marked <;> rfl

private theorem mark_failed (marked : Bool) (z : Result N Unit) :
    (mark marked z).outcome.failedFlag = z.outcome.failedFlag := by
  cases marked
  · rfl
  · cases h : z.outcome with
    | failed => simp [mark,ReachedInternalLiveDraft.internalize,ReachedInternalLiveDraft.restore,h]
    | factor d p => simp [mark,ReachedInternalLiveDraft.internalize,ReachedInternalLiveDraft.restore,h]
    | row W => cases W <;> simp [mark,ReachedInternalLiveDraft.internalize,ReachedInternalLiveDraft.restore,h,Outcome.failedFlag]

private theorem counted_mark {T : Type} (marked : Bool) (step : T → Result N Unit) (raw alg cand : ℕ)
    (t : Tape T raw) :
    failed (ReachedFloorCounterDraft.onBook (fun b => mark marked (step b)) raw alg cand t).2 =
      failed (ReachedFloorCounterDraft.onBook step raw alg cand t).2 := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        obtain ⟨head,tail⟩ := t
        have same : (step head).next = () := Subsingleton.elim _ _
        have markedSame : (mark marked (step head)).next = () := Subsingleton.elim _ _
        simp only [ReachedFloorCounterDraft.onBook,MainInternalFreshTape.toList,AuxiliaryExecutedCounters.counted,
          mark_charge,mark_failed,same,markedSame]
        split
        · exact ih _ _ tail
        · simp only [failed,mark_failed]

structure Prices (invAlg invRaw : ℕ) (D P Z K : Finset Point) : Prop where
  raw : rankSpace D.card≤256*invRaw*K.card
  rational : P.card≤4*invAlg*K.card
  candidate : Z.card≤16*K.card

theorem debit (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool)
    {invAlg invRaw : ℕ} (algPos : 0 < invAlg) (rawPos : 0 < invRaw)
    {D P Z K : Finset Point} {a b : Point → ℕ}
    {GR GA C : Type} [Fintype GR] [Fintype GA] [Fintype C] [Nonempty GR] [Nonempty GA] [Nonempty C]
    (S : Code N r.params.p r.params.y r.params.Y D a b Unit GR GA C)
    (localLaw : ∀ g : Result N Unit → ℝ, (once r rh grh child marked).mean g =
      avg (fun t : RankBlock D GR GA C => g (mark marked (RoutedSourceTransaction.trial S () t))))
    (gates : GateBounds S P Z K) (pD : P⊆D) (zP : Z⊆P) (kZ : K⊆Z)
    (prices : Prices invAlg invRaw D P Z K) :
    (frame r rh grh child marked (rawFromInverse invRaw N) (algebraicCap N invAlg) (candidateCap N)).mean failed ≤
      1/(budgetScale N : ℝ) := by
  let rank : Nonempty (Fin (rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  let nonempty := MainInternalRecursiveExecution.tapeNonempty (RankBlock D GR GA C) (rawFromInverse invRaw N)
  rw [frame,map_mean,ReachedFloorCounterDraft.counted_mean _ _ localLaw]
  simp_rw [counted_mark marked (RoutedSourceTransaction.trial S ())]
  have search (t : SearchTape N D GR GA C invRaw) :
      (ReachedFloorCounterDraft.onBook (RoutedSourceTransaction.trial S ()) (rawFromInverse invRaw N)
        (algebraicCap N invAlg) (candidateCap N) t).2 =
        (RoutedSourceTransaction.run S invAlg invRaw t ()).2 := by
    unfold ReachedFloorCounterDraft.onBook RoutedSourceTransaction.run RoutedSourceTransaction.search
    exact congrArg Prod.snd (AuxiliaryExecutedCounters.output (RoutedSourceTransaction.trial S)
      (MainInternalFreshTape.toList (rawFromInverse invRaw N) t) (algebraicCap N invAlg) (candidateCap N) ())
  simp_rw [search]
  rw [avg]
  have count : (∑ t : SearchTape N D GR GA C invRaw, failed (RoutedSourceTransaction.run S invAlg invRaw t ()).2) =
      (((univ : Finset (SearchTape N D GR GA C invRaw)).filter
        (fun t => (RoutedSourceTransaction.run S invAlg invRaw t ()).2.failedFlag=true)).card : ℝ) := by
    unfold failed
    rw [←Finset.sum_filter]
    simp
  rw [count]
  exact RoutedSourceTransaction.abortProbability S gates pD zP kZ invAlg algPos rawPos
    prices.rational prices.candidate prices.raw ()

end MainHybridFrameDebitCm

#print axioms MainHybridFrameDebitCm.debit
