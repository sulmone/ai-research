/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureQuotaCm
public import CofinalIdealWinningFloorCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRadixTableCm

@[expose] public section

/-! Charge Wide-first erasure on the unchanged field and Wide word.
The later Narrow computation can depend on both the Wide result and
its unread suffix. Only its reached good leaves incur this debit. -/
noncomputable section
namespace CofinalWideFirstErasureCm

open BitTape BitXCode BitTape.Packing
open FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateCompletionMaskCm (Certificate covered find)
open CappedPrivateDescendantDemandCm (Record requests)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Resident)
open WideReachedQueueBookCm (Book reader outcome foundFactor)
open WideReachedQueueArchiveCm (items certificates)
open WideReachedErasureMarginalsCm (table)
open WideReachedErasurePoolCm (bad)
open FifthOwnRationalPopulation (rationalCutoff)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open ReachedProductMeanDraft (avg)
open PrivateVirtualUniform (indicator prob)
open CofinalIdealWinningFloorCm (readEvent read_mass)
open private find_mem from PrivateRadixTableCm
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6100000

/-- Analytic coverage for the lower interval. Its payloads are used
only for key membership in the comparison of the two counts. -/
def lowerCover (top : ℕ) : List Certificate :=
  (List.range (top+1)).map (fun p => (p, T.nil))

private theorem append_coverage (a b : List Certificate) (p : ℕ) :
    covered (a ++ b) p = true ↔ covered a p = true ∨ covered b p = true := by
  unfold covered
  induction a with
  | nil => simp [find]
  | cons c cs ih =>
    by_cases eq : p = c.1
    · simp [find, eq]
    · simp [find, eq, ih]

theorem lower_key {p top : ℕ} (small : p ≤ top) : covered (lowerCover top) p = true := by
  apply WideReachedQueueCoverageCm.covered_of_record
  exact ⟨(p,T.nil), List.mem_map.mpr ⟨p, List.mem_range.mpr (Nat.lt_succ_of_le small), rfl⟩, rfl⟩

private theorem lower_only {p top : ℕ} (hit : covered (lowerCover top) p = true) : p ≤ top := by
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp hit
  have member := find_mem _ _ found
  obtain ⟨i, mem, eq⟩ := List.mem_map.mp member
  have key : i = p := congrArg Prod.fst eq
  have below := List.mem_range.mp mem
  omega

theorem lower_complete {N : ℕ} (main : List (Record N)) (lo top : ℕ) :
    ∀ p, HistoryDemandClosureCm.MainOffered main p → lo < p → p ≤ top →
      covered (lowerCover top) p = true :=
  fun _ _ _ hit => lower_key hit

private theorem filter_mono {X : Type} (rows : List X) (f g : X → Bool)
    (each : ∀ x ∈ rows, f x = true → g x = true) :
    (rows.filter f).length ≤ (rows.filter g).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons row rest ih =>
    have later := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
    cases kept : f row with
    | false =>
      cases native : g row <;> simp [kept, native] <;> omega
    | true =>
      have native := each row List.mem_cons_self kept
      simpa [kept,native] using later

/-- A checked all-lower-key completion and clear first report can only
add rows to the analytic count on the very same Wide certificates. -/
theorem count_le {N : ℕ} (main : List (Record N)) (lo top hi : ℕ)
    (wide narrow : List Certificate) (report : List Bool)
    (clear : ¬LaterBandTargetLatchCm.missed report)
    (complete : ∀ p∈(requests lo hi main).flatten, p≤top → covered narrow p=true) :
    (SuccessfulDescendantMaskCm.mask main (WideCompletionGateCm.qualified [] wide (lowerCover top)) lo hi).count true ≤
      (SuccessfulDescendantMaskCm.mask main (WideCompletionGateCm.qualified report wide narrow) lo hi).count true := by
  rw [SuccessfulDescendantMaskCm.row_count, SuccessfulDescendantMaskCm.row_count]
  apply filter_mono
  intro r existsRow kept
  obtain ⟨wins, hit⟩ := Bool.and_eq_true_iff.mp kept
  apply Bool.and_eq_true_iff.mpr
  refine ⟨wins, List.all_eq_true.mpr (fun p mem => ?_)⟩
  have required : p ∈ (requests lo hi main).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map_of_mem existsRow, mem⟩
  have observed := List.all_eq_true.mp hit p mem
  change covered (wide ++ lowerCover top) p = true at observed
  have key := (append_coverage wide (lowerCover top) p).mp observed
  rw [WideCompletionGateCm.qualified, WideCompletionGateCm.eligible, ite_eq_right clear]
  apply (append_coverage wide narrow p).mpr
  exact key.imp id (fun small => complete p required (lower_only small))

structure Leaf where
  narrow : List Certificate
  firstReport : List Bool
  measuredCount : ℕ

def wideCerts {N : ℕ} (ps : List ℕ) (occurrence ordinal : ℕ) (outs : List (Outcome N Word)) : List Certificate :=
  certificates (items occurrence ordinal ps outs)

def admittedFailure {N : ℕ} (main : List (Record N)) (ps : List ℕ)
    (occurrence ordinal lower top hi want : ℕ) (outs : List (Outcome N Word)) (leaf : Leaf) : Prop :=
  ¬LaterBandTargetLatchCm.missed leaf.firstReport ∧
  (∀ p∈(requests lower hi main).flatten, p≤top → covered leaf.narrow p=true) ∧
  leaf.measuredCount = (SuccessfulDescendantMaskCm.mask main
    (WideCompletionGateCm.qualified leaf.firstReport (wideCerts ps occurrence ordinal outs) leaf.narrow) lower hi).count true ∧
  leaf.measuredCount < want ∧ ¬foundFactor outs

def wideFailure {N : ℕ} (main : List (Record N)) (ps : List ℕ)
    (occurrence ordinal lower top hi want : ℕ) (outs : List (Outcome N Word)) : Prop :=
  (SuccessfulDescendantMaskCm.mask main (WideCompletionGateCm.qualified []
    (wideCerts ps occurrence ordinal outs) (lowerCover top)) lower hi).count true < want ∧
  ¬foundFactor outs

theorem included {N : ℕ} (main : List (Record N)) (ps : List ℕ)
    (occurrence ordinal lower top hi want : ℕ) (outs : List (Outcome N Word)) (leaf : Leaf)
    (hit : admittedFailure main ps occurrence ordinal lower top hi want outs leaf) :
    wideFailure main ps occurrence ordinal lower top hi want outs := by
  obtain ⟨clear, complete, measured, short, noFactor⟩ := hit
  have low := count_le main lower top hi (wideCerts ps occurrence ordinal outs) leaf.narrow leaf.firstReport clear complete
  rw [← measured] at low
  exact ⟨low.trans_lt short, noFactor⟩

def charged {N : ℕ} (c : Mount N) (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : List (Outcome N Word) → Reader Leaf) : Reader Prop :=
  (reader c ps).bind fun outs => (next outs).bind fun leaf =>
    .done (admittedFailure main ps occurrence ordinal lower top hi want outs leaf)

/-- The monitored event uses the same actual Wide word and the
unchanged Narrow suffix, including the exact trailing unread bits. -/
theorem stopped {N : ℕ} (c : Mount N) (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : List (Outcome N Word) → Reader Leaf)
    {bits middle tail : List Bool} {outs : List (Outcome N Word)} {leaf : Leaf}
    (wide : (reader c ps).read bits = some (outs,middle))
    (narrow : (next outs).read middle = some (leaf,tail)) :
    (charged c main occurrence ordinal lower top hi want ps next).read bits =
      some (admittedFailure main ps occurrence ordinal lower top hi want outs leaf, tail) := by
  simp only [charged, Reader.execute_bind, wide, narrow, Reader.read]

private theorem local_charge {N : ℕ} (c : Mount N) (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : List (Outcome N Word) → Reader Leaf) :
    (charged c main occurrence ordinal lower top hi want ps next).mean indicator ≤
      avg (fun b : Book c ps => indicator (wideFailure main ps occurrence ordinal lower top hi want (outcome c ps b))) := by
  have pay :
      (reader c ps).mean (fun outs => indicator (wideFailure main ps occurrence ordinal lower top hi want outs)) =
        avg (fun b : Book c ps => indicator
          (wideFailure main ps occurrence ordinal lower top hi want (outcome c ps b))) :=
    WideReachedChildBookCm.sample_mean [] (reader c ps) (reader c ps).depth le_rfl _
  rw [← pay, charged, Reader.mean_bind]
  apply PrintedDovetailRound.mean_mono
  intro outs
  rw [Reader.mean_bind]
  change (next outs).mean (fun leaf => indicator (admittedFailure main ps occurrence ordinal lower top hi want outs leaf)) ≤
    indicator (wideFailure main ps occurrence ordinal lower top hi want outs)
  rw [← Reader.mean_const (next outs) (indicator (wideFailure main ps occurrence ordinal lower top hi want outs))]
  apply PrintedDovetailRound.mean_mono
  intro leaf
  by_cases actual : admittedFailure main ps occurrence ordinal lower top hi want outs leaf
  · exact (ite_eq_left actual).trans_le (ite_eq_left (included main ps occurrence ordinal lower top hi want outs leaf actual)).symm.le
  · exact (ite_eq_right actual).trans_le (PrivateVirtualUniform.indicator_nonneg _)

theorem indicator_ite {p q : Prop} [Decidable q] (same : p ↔ q) :
    indicator p ≤ if q then (1:ℝ) else 0 := by
  by_cases yes : p
  · exact (ite_eq_left yes).trans_le (ite_eq_left (same.mp yes)).symm.le
  · exact (ite_eq_right yes).trans_le (ite_eq_right (fun hit => yes (same.mpr hit))).symm.le

/-- Integrate the good post-Narrow failures against the original
unconditioned Wide law. There is no conditional Narrow selection. -/
theorem quota {N : ℕ} {X : Type} [Fintype X] (mount : X → Mount N)
    (occurrence ordinal top lower columns width : ℕ) (main : List (Record N))
    (next : X → List (Outcome N Word) → Reader Leaf)
    (resident : ∀ a, Resident (mount a))
    (cols : 0<columns) (inventory : main.length≤64*columns)
    (successful : 48*columns≤(MainOutcomeBitsCm.flags main).count true)
    (fits : Survey.largest (requests lower (rationalCutoff N) main)≤width)
    (live : ∀ a p,p∈WideMainDemandCm.primes top (rationalCutoff N) main →
      ReachedAuxiliarySource.inPrimeInterval (mount a).field.S.base (mount a).field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (rationalCutoff N) main, avg (bad mount p)≤δ) :
    let hi := rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    avg (fun a => (charged (mount a) main occurrence ordinal lower top hi (32*columns) ps (next a)).mean indicator) ≤
      4*(width:ℝ)*(δ+1/(budgetScale N:ℝ)) := by
  intro hi ps
  have analytic := WideReachedErasureQuotaCm.quota mount occurrence ordinal top lower columns width
    main (fun _ => lowerCover top) (fun _ => []) (fun _ => by simp [LaterBandTargetLatchCm.missed])
    resident cols inventory successful fits (fun _ => lower_complete main lower top) live δ nonnegative badTail
  apply le_trans _ analytic
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro a _
  apply (local_charge (mount a) main occurrence ordinal lower top hi (32*columns) ps (next a)).trans
  unfold avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro b _
  exact indicator_ite Iff.rfl

theorem finite_quota {N : ℕ} {X : Type} [Fintype X] (mount : X → Mount N)
    (occurrence ordinal top lower columns width fuel : ℕ) (main : List (Record N))
    (next : X → List (Outcome N Word) → Reader Leaf)
    (resident : ∀ a, Resident (mount a))
    (cols : 0<columns) (inventory : main.length≤64*columns)
    (successful : 48*columns≤(MainOutcomeBitsCm.flags main).count true)
    (fits : Survey.largest (requests lower (rationalCutoff N) main)≤width)
    (live : ∀ a p,p∈WideMainDemandCm.primes top (rationalCutoff N) main →
      ReachedAuxiliarySource.inPrimeInterval (mount a).field.S.base (mount a).field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (rationalCutoff N) main, avg (bad mount p)≤δ)
    (room : ∀ a, (charged (mount a) main occurrence ordinal lower top (rationalCutoff N)
      (32*columns) (WideMainDemandCm.primes top (rationalCutoff N) main) (next a)).depth≤fuel) :
    let hi := rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    avg (fun a => prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
      readEvent (charged (mount a) main occurrence ordinal lower top hi (32*columns) ps (next a))
        (fun p => p) (List.ofFn w))) ≤ 4*(width:ℝ)*(δ+1/(budgetScale N:ℝ)) := by
  intro hi ps
  have readPay (a : X) :=
    read_mass (charged (mount a) main occurrence ordinal lower top hi (32*columns) ps (next a))
      (fun p => p) fuel (room a)
  simp_rw [readPay]
  exact quota mount occurrence ordinal top lower columns width main next resident cols inventory successful
    fits live δ nonnegative badTail

end CofinalWideFirstErasureCm

#print axioms CofinalWideFirstErasureCm.count_le
#print axioms CofinalWideFirstErasureCm.stopped
#print axioms CofinalWideFirstErasureCm.quota
#print axioms CofinalWideFirstErasureCm.finite_quota
