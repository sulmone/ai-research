/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetCoverageCm
public import NarrowBandCommitTraceCm
public import FreshAuxFairDebitCm
public import CofinalIdealWinningFloorCm

@[expose] public section

/-! Debit the miss bit of the actual dense commit from shell coverage
for the original target keys on one shared grouped producer reader. -/
noncomputable section
namespace CofinalIdealNarrowLossCm

open scoped Classical BigOperators
open BitTape Real IntegerInputScales
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator)
open BandShellRequestsCm (Request labels)
open BulkMarkedRadixCm (Entry)
open NarrowSourceRepliesCm (Item exactHits)
open NarrowBandCommitTraceCm (kept)
open NarrowBandCommitQueueCm (missed state)
open NarrowBandCommitTraceCm (replies)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open NarrowTargetBandCommitCm (Evidence)
open BitTape.Packing (batch)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5250000

structure Receipt (width : ℕ) where
  source : List Request
  bulk : List Entry
  items : List Item
  origins : items.map Item.source = source
  actual : exactHits width bulk 0 items
  matched : ∀ item ∈ items, item.good

def shell {width : ℕ} (r : Receipt width) (p : ℕ) : Prop :=
  ∃ q ∈ r.source, q.archive.parent = p ∧ ∃ l ∈ labels q, ∃ e ∈ r.bulk, e.tag = l

def miss {width : ℕ} (targets : List ℕ) (r : Receipt width) : Prop :=
  missed (kept r.items targets) = true

theorem all_committed {width : ℕ} (r : Receipt width) (targets : List ℕ)
    (hits : ∀ p ∈ targets, shell r p) : missed (kept r.items targets) = false := by
  induction targets with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s, _, _, _, _, picked, _, _⟩ :=
      NarrowBandTargetCoverageCm.live (wTarget := width) (i := 0)
        r.origins r.actual r.matched (show (p :: ps)[0]? = some p from rfl)
        (hits p List.mem_cons_self)
    have later := ih (fun q h => hits q (List.mem_cons_of_mem _ h))
    change (!(((NarrowBandTargetLookupCm.first p r.items).map Item.reply).isSome) ||
      missed (kept r.items ps)) = false
    rw [picked, later]
    rfl

/-- Actual reports from the supplied physical pair replies are all
successful on shell coverage, preserving the previous failure latch. -/
theorem committed {width : ℕ} (s : Store FreshSetupEntryCm.Tape Cell)
    (r : Receipt width) (targets : List ℕ) (old : List Public) (keys : List Cell) (bad : Bool)
    (ready : ∀ item ∈ r.items, ∀ bulk ∈ item.bulk.toList, Nonempty (Evidence s item.source.archive bulk))
    (hits : ∀ p ∈ targets, shell r p) :
    ∃ new nextKeys work, (NarrowBandCommitQueueCm.block true).Exec
      (state s (batch id (replies r.items targets)) [] keys (stream old).reverse bad)
      (state s [] [] nextKeys (stream new).reverse bad) work := by
  obtain ⟨new, nextKeys, work, trace⟩ := NarrowBandCommitTraceCm.traced s r.items targets ready old keys
  have physical := NarrowBandCommitQueueCm.reached trace true bad
  rw [all_committed r targets hits, Bool.and_false, Bool.or_false] at physical
  exact ⟨new, nextKeys, work + 1, physical⟩

theorem missing_shell {width : ℕ} (r : Receipt width) (targets : List ℕ)
    (bad : miss targets r) : ∃ p ∈ targets.toFinset, ¬ shell r p := by
  by_contra h
  have done := all_committed r targets (fun p m => by
    by_contra lacks
    exact h ⟨p, List.mem_toFinset.mpr m, lacks⟩)
  unfold miss at bad
  rw [done] at bad
  cases bad

theorem band_mean {width : ℕ} (r : Reader (Receipt width)) (targets : List ℕ) (loss : ℝ)
    (paid : ∀ p ∈ targets, r.mean (fun o => indicator (¬ shell o p)) ≤ loss) :
    r.mean (fun o => indicator (miss targets o)) ≤ (targets.toFinset.card : ℝ) * loss := by
  have localBound :
      r.mean (fun o => indicator (miss targets o)) ≤
        r.mean (fun o => indicator (∃ p ∈ targets.toFinset, ¬ shell o p)) := by
    apply PrintedDovetailRound.mean_mono
    intro o
    by_cases bad : miss targets o
    · exact (ite_eq_left bad).trans_le (ite_eq_left (missing_shell o targets bad)).symm.le
    · change (if miss targets o then (1 : ℝ) else 0) ≤ _
      rw [ite_eq_right bad]
      exact PrivateVirtualUniform.indicator_nonneg _
  have union :
      r.mean (fun o => indicator (∃ p ∈ targets.toFinset, ¬ shell o p)) ≤
        ∑ p ∈ targets.toFinset, r.mean (fun o => indicator (¬ shell o p)) := by
    have point (s : Finset ℕ) :
        r.mean (fun o => ∑ p ∈ s, indicator (¬ shell o p)) =
          ∑ p ∈ s, r.mean (fun o => indicator (¬ shell o p)) := by
      induction s using Finset.induction_on with
      | empty => simp [mean_const]
      | @insert p s absent ih =>
        simp only [Finset.sum_insert absent, mean_add, ih]
    rw [← point targets.toFinset]
    apply PrintedDovetailRound.mean_mono
    intro o
    by_cases h : ∃ p ∈ targets.toFinset, ¬ shell o p
    · obtain ⟨p, mem, bad⟩ := h
      calc
        _ = 1 := ite_eq_left ⟨p, mem, bad⟩
        _ = indicator (¬ shell o p) := (ite_eq_left bad).symm
        _ ≤ _ := Finset.single_le_sum
          (f := fun q => indicator (¬ shell o q))
          (fun _ _ => PrivateVirtualUniform.indicator_nonneg _) mem
    · calc
        _ = 0 := ite_eq_right h
        _ ≤ _ := Finset.sum_nonneg (fun _ _ => PrivateVirtualUniform.indicator_nonneg _)
  refine (localBound.trans union).trans ?_
  simpa only [indicator, Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (fun p m => paid p (List.mem_toFinset.mp m)))

theorem band_exponential {N width : ℕ} (r : Reader (Receipt width)) (targets : List ℕ)
    (rate amplification : ℝ)
    (card : (targets.toFinset.card : ℝ) ≤ exp (rate * H N))
    (paid : ∀ p ∈ targets, r.mean (fun o => indicator (¬ shell o p)) ≤
      exp (-(amplification * H N))) :
    r.mean (fun o => indicator (miss targets o)) ≤ exp (-((amplification - rate) * H N)) := by
  apply (band_mean r targets _ paid).trans
  refine (mul_le_mul_of_nonneg_right card (exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1
  ring

/-- Combine one shared band draw with the actual varying cut from its
public prefix. Admission may use that prefix and the original array. -/
theorem after_prefix {A : Type*} {N width : ℕ} (before : Reader A)
    (r : A → Reader (Receipt width)) (targets : A → List ℕ) (admit : A → Prop)
    (rate amplification : ℝ)
    (card : ∀ a, admit a → ((targets a).toFinset.card : ℝ) ≤ exp (rate * H N))
    (paid : ∀ a, admit a → ∀ p ∈ targets a,
      (r a).mean (fun o => indicator (¬ shell o p)) ≤ exp (-(amplification * H N))) :
    (before.bind (fun a => (r a).bind (fun o => .done (admit a ∧ miss (targets a) o)))).mean
      indicator ≤ exp (-((amplification - rate) * H N)) *
        before.mean (fun a => indicator (admit a)) :=
  CofinalIdealWinningFloorCm.conditional_stage before r admit (fun a => miss (targets a)) _
    (fun a ha => band_exponential (N := N) (r a) (targets a) rate amplification (card a ha) (paid a ha))

end CofinalIdealNarrowLossCm

#print axioms CofinalIdealNarrowLossCm.all_committed
#print axioms CofinalIdealNarrowLossCm.committed
#print axioms CofinalIdealNarrowLossCm.band_exponential
#print axioms CofinalIdealNarrowLossCm.after_prefix
