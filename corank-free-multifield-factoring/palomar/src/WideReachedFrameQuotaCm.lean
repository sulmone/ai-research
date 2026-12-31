module

public import RelaxedTerminalReaderCm
public import RoutedSourceTransactionBounds
import all RoutedSourceTransactionBounds
import all RelaxedTerminalReaderCm

@[expose] public section

/-! Isolate the one-row probability inputs for independently chosen
rational and algebraic cutoffs. The same bounded physical reader uses
Brown's stopped-counter debit once its local report law is established. -/
noncomputable section
namespace WideReachedFrameQuotaCm

open Filter Real Finset
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FieldIncidences (Point)
open FifthOwnRawSearch (rankSpace)
open FifthRecursiveSourceTransaction (Result)
open RoutedSourceTransaction (Code RankBlock SearchTape GateBounds algebraicCap candidateCap)
open FifthPrintedStoppedSource (rawFromInverse)
open MainInternalDepthFirst (budgetScale)
open ReachedProductMeanDraft (avg)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open AuxiliaryExecutedFrame (Mode restoreFlag)
open AuxiliaryExecutedCounters (charge)
open BitTape.Trial.Auxiliary (raised)
open BitYSource.Rank (Request)
open RelaxedTerminalReaderCm (onceReader frameReader)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

structure Prices (inv : ℕ) (D P Z K : Finset Point) : Prop where
  raw : rankSpace D.card ≤ 256*inv*K.card
  rational : P.card ≤ 4*inv*K.card
  candidate : Z.card ≤ 16*K.card

/-- The local mean and its clean part pay the literal three counters. -/
theorem prices {inv : ℕ} {D P Z K : Finset Point} {μ volume : ℝ}
    (invPos : 0 < inv) (meanPos : 0 < μ) (kept : μ/4 ≤ (K.card : ℝ))
    (ordinary : (Z.card : ℝ) ≤ 3*μ/2) (rational : (P.card : ℝ) ≤ (inv : ℝ)*μ)
    (padded : (rankSpace D.card : ℝ) ≤ 4*volume+2) (volumeCost : 4*volume ≤ (inv : ℝ)*μ) :
    Prices inv D P Z K := by
  have size : 0 < K.card := Nat.cast_pos.mp ((div_pos meanPos (by norm_num)).trans_le kept)
  have enough : 1 ≤ (inv : ℝ) * K.card :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr invPos) (Nat.one_le_cast.mpr size)
  have cost : (inv : ℝ)*μ ≤ 4*(inv : ℝ)*K.card := by
    nlinarith only [mul_le_mul_of_nonneg_left kept (Nat.cast_nonneg (α:=ℝ) inv)]
  have raw : (rankSpace D.card : ℝ) ≤ 256*(inv : ℝ)*K.card := by
    nlinarith only [padded,volumeCost,cost,enough]
  have rat := rational.trans cost
  have cand : (Z.card : ℝ) ≤ 16*K.card := by linarith only [kept,ordinary,Nat.cast_nonneg (α:=ℝ) K.card]
  exact ⟨by exact_mod_cast raw,by exact_mod_cast rat,by exact_mod_cast cand⟩

variable {N : ℕ}

def fails (o : Outcome N Word) : ℝ := if o.failedFlag then 1 else 0

private theorem mapped_drive (m : Mode) (once : Reader (Result N Unit)) (raw alg cand : ℕ) :
    (ReachedFloorCounterDraft.drive (mapped once (raised m)) raw alg cand).mean (fun o => fails o.2) =
      (ReachedFloorCounterDraft.drive once raw alg cand).mean (fun o => fails o.2) := by
  induction raw generalizing alg cand with
  | zero => rfl
  | succ raw ih =>
    cases alg with
    | zero => rfl
    | succ alg =>
      cases cand with
      | zero => rfl
      | succ cand =>
        rw [ReachedFloorCounterDraft.drive,ReachedFloorCounterDraft.drive,mean_bind,map_mean,mean_bind]
        apply congrArg (once.mean)
        funext z
        have flag : (raised m z).outcome.failedFlag = z.outcome.failedFlag := restoreFlag m z.outcome
        have chargeEq : charge (raised m z) = charge z := rfl
        rw [flag,chargeEq]
        split
        · simpa only [mean_bind,mean] using ih (alg+1-(charge z).algebraic) (cand+1-(charge z).candidates)
        · simp only [mean,fails,flag]

theorem debit (r : Request N) (m : Mode) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (inv : ℕ) (positive : 0 < inv)
    {D P Z K : Finset Point} {a b : Point → ℕ}
    {GR GA C : Type} [Fintype GR] [Fintype GA] [Fintype C] [Nonempty GR] [Nonempty GA] [Nonempty C]
    (S : Code N m.prime r.params.y r.params.Y D a b Unit GR GA C)
    (localLaw : ∀ g : Result N Unit → ℝ, (onceReader r m rh grh child).mean g =
      avg (fun t : RankBlock D GR GA C => g (RoutedSourceTransaction.trial S () t)))
    (gates : GateBounds S P Z K) (rD : P ⊆ D) (zR : Z ⊆ P) (kZ : K ⊆ Z) (paid : Prices inv D P Z K) :
    (frameReader r m rh grh child (rawFromInverse inv N) (algebraicCap N inv) (candidateCap N)).mean fails ≤
      1/(budgetScale N : ℝ) := by
  let rank : Nonempty (Fin (rankSpace D.card)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  let books (n : ℕ) : Nonempty (MainInternalChildLoop.Tape (RankBlock D GR GA C) n) :=
    MainInternalRecursiveExecution.tapeNonempty _ n
  let nonempty := books (rawFromInverse inv N)
  unfold frameReader
  rw [map_mean,mapped_drive,ReachedFloorCounterDraft.counted_mean _ _ localLaw]
  have search (t : SearchTape N D GR GA C inv) :
      (ReachedFloorCounterDraft.onBook (RoutedSourceTransaction.trial S ()) (rawFromInverse inv N) (algebraicCap N inv) (candidateCap N) t).2 =
        (RoutedSourceTransaction.run S inv inv t ()).2 := by
    unfold ReachedFloorCounterDraft.onBook RoutedSourceTransaction.run RoutedSourceTransaction.search
    exact congrArg Prod.snd (AuxiliaryExecutedCounters.output (RoutedSourceTransaction.trial S)
      (MainInternalFreshTape.toList (rawFromInverse inv N) t) (algebraicCap N inv) (candidateCap N) ())
  simp_rw [search]
  rw [avg]
  have count : (∑ t : SearchTape N D GR GA C inv, fails (RoutedSourceTransaction.run S inv inv t ()).2) =
      (((univ : Finset (SearchTape N D GR GA C inv)).filter
        (fun t => (RoutedSourceTransaction.run S inv inv t ()).2.failedFlag=true)).card : ℝ) := by
    unfold fails
    rw [←Finset.sum_filter]
    simp
  rw [count]
  exact RoutedSourceTransaction.abortProbability (invRaw:=inv) S gates rD zR kZ inv positive positive
    paid.rational paid.candidate paid.raw ()

end WideReachedFrameQuotaCm

#print axioms WideReachedFrameQuotaCm.debit
