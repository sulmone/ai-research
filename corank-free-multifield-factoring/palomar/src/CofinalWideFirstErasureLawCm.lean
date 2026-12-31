/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstErasureCm
public import WideReachedErasureRawMixCm
public import PrivateMixedDriverTailCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWideFirstErasureCm

@[expose] public section

/-! Keep the original finite resident law, including absent fields.
Each accepted field uses its own reached Wide reader and its own
adaptive Narrow continuation. -/
noncomputable section
namespace CofinalWideFirstErasureLawCm

open BitTape BitTape.Packing
open FiniteExpectation
open FairStoppedSuffix (Reader)
open RelaxedDispatchCm (Mount)
open CappedPrivateDescendantDemandCm (Record requests)
open WideReachedErasureRawMixCm (minimum bad)
open WideReachedTreeDebitCm (Resident)
open WideReachedQueueBookCm (Book outcome foundFactor)
open WideReachedErasureMarginalsCm (table)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open FifthOwnRationalPopulation (rationalCutoff)
open CofinalWideFirstErasureCm (Leaf lowerCover lower_complete charged wideFailure wideCerts admittedFailure)
open ReachedProductMeanDraft (avg)
open PrivateVirtualUniform (indicator)
open private local_charge from CofinalWideFirstErasureCm
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 33500
set_option maxHeartbeats 6400000

def debit {N : ℕ} {X : Type} (observation : X → Option (Mount N)) (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : X → Mount N → List (Outcome N Word) → Reader Leaf) (x : X) : ℝ :=
  match observation x with
  | none => 0
  | some c => (charged c main occurrence ordinal lower top hi want ps (next x c)).mean indicator

/-- The physically preserved erasure mask fixes the same clean count
used by the downstream solver ledger. -/
theorem reached_leaf {N : ℕ} (ledger : PrivateMixedDriverTailCm.Ledger N)
    (main : List (Record N)) (ps : List ℕ) (occurrence ordinal lower top hi want : ℕ)
    (outs : List (Outcome N Word)) (narrow : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (clear : ¬LaterBandTargetLatchCm.missed report)
    (complete : ∀ p∈(requests lower hi main).flatten, p≤top →
      PrivateCompletionMaskCm.covered narrow p=true)
    (mask : ledger.resident.erasure WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask main
        (WideCompletionGateCm.qualified report (wideCerts ps occurrence ordinal outs) narrow) lower hi))
    (short : ledger.count < want) (noFactor : ¬ foundFactor outs) :
    admittedFailure main ps occurrence ordinal lower top hi want outs ⟨narrow,report,ledger.count⟩ := by
  have wire : BitTape.bits ledger.mask = _ := ledger.actualMask.symm.trans mask
  have literal := List.map_injective_iff.mpr
    (show Function.Injective Cell.bit from fun _ _ h => Cell.bit.inj h) wire
  have measured : ledger.count =
      (SuccessfulDescendantMaskCm.mask main
        (WideCompletionGateCm.qualified report (wideCerts ps occurrence ordinal outs) narrow) lower hi).count true :=
    congrArg (fun bs : List Bool => bs.count true) literal
  exact ⟨clear,complete,measured,short,noFactor⟩

theorem quota {N : ℕ} {X : Type} (law : Law X) (observation : X → Option (Mount N))
    (occurrence ordinal top lower columns width : ℕ) (main : List (Record N))
    (next : X → Mount N → List (Outcome N Word) → Reader Leaf)
    (resident : ∀ a∈law.support, ∀ c, observation a = some c → Resident c)
    (cols : 0<columns) (inventory : main.length≤64*columns)
    (successful : 48*columns≤(MainOutcomeBitsCm.flags main).count true)
    (fits : Survey.largest (requests lower (rationalCutoff N) main)≤width)
    (live : ∀ a∈law.support, ∀ c, observation a = some c →
      ∀ p∈WideMainDemandCm.primes top (rationalCutoff N) main,
        ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (rationalCutoff N) main, law.mean (bad observation p)≤δ) :
    let hi := rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    law.mean (debit observation main occurrence ordinal lower top hi (32*columns) ps next) ≤
      4*(width:ℝ)*(δ+1/(budgetScale N:ℝ)) := by
  intro hi ps
  have margin : 0<16*columns := by omega
  have enough : 32*columns+16*columns≤(MainOutcomeBitsCm.flags main).count true := by omega
  let shadow := minimum observation ps occurrence ordinal (fun _ => lowerCover top)
    (fun _ => []) main lower hi (32*columns)
  have compared : law.mean (debit observation main occurrence ordinal lower top hi (32*columns) ps next) ≤
      law.mean shadow := by
    apply law.mono
    intro x _
    cases existsField : observation x with
    | none => simp only [debit, shadow, minimum, existsField, le_refl]
    | some c =>
      simp only [debit, shadow, minimum, existsField]
      apply (local_charge c main occurrence ordinal lower top hi (32*columns) ps (next x c)).trans
      unfold avg
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro b _
      exact CofinalWideFirstErasureCm.indicator_ite Iff.rfl
  have price := WideReachedErasureRawMixCm.below law observation occurrence ordinal top lower
    (32*columns) (16*columns) main (fun _ => lowerCover top) (fun _ => [])
    (fun _ _ => by simp [LaterBandTargetLatchCm.missed]) resident margin enough
    (fun _ _ => lower_complete main lower top) live δ nonnegative badTail
  apply (compared.trans price).trans
  let factor := δ+1/(budgetScale N:ℝ)
  have factorNonnegative : 0≤factor := add_nonneg nonnegative (by positivity)
  have qty := (WideReachedErasureQuotaCm.occurrences main lower hi width fits).trans
    (Nat.mul_le_mul_right width inventory)
  have castQty : ((requests lower hi main).flatten.length:ℝ)≤64*(columns:ℝ)*width := by exact_mod_cast qty
  have den : (0:ℝ)<(16*columns:ℕ) := Nat.cast_pos.mpr margin
  apply (div_le_iff₀ den).mpr
  have charge := mul_le_mul_of_nonneg_right castQty factorNonnegative
  push_cast
  change ((requests lower hi main).flatten.length:ℝ)*factor≤4*(width:ℝ)*factor*(16*(columns:ℝ))
  nlinarith only [charge]

end CofinalWideFirstErasureLawCm

#print axioms CofinalWideFirstErasureLawCm.quota
#print axioms CofinalWideFirstErasureLawCm.reached_leaf
