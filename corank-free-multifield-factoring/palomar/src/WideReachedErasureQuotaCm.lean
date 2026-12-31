/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasurePoolCm

@[expose] public section

/-! Price the actual query occurrences by a per-row serialized room,
then compare the resulting miss debit with the clean 32-fold quota. -/
noncomputable section
namespace WideReachedErasureQuotaCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record requests)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Resident)
open WideReachedQueueBookCm (Book outcome foundFactor)
open WideReachedErasureMarginalsCm (table)
open WideReachedErasurePoolCm (bad)
open PrivateCompletionMaskCm (Certificate covered)
open ReachedProductMeanDraft (avg)
open MainInternalDepthFirst (budgetScale)
open scoped Classical

set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

private theorem keys_width (ks : List ℕ) : ks.length≤Survey.wr ks := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    change (p::ps).length≤width (.pair (num p) (BitYPrivate.listTree num ps))
    change ps.length≤width (BitYPrivate.listTree num ps) at ih
    simp only [List.length_cons,TreeIO.pair_width]
    omega

theorem occurrences {N : ℕ} (main : List (Record N)) (lower upper M : ℕ)
    (fits : Survey.largest (requests lower upper main)≤M) :
    (requests lower upper main).flatten.length≤ main.length*M := by
  have inside := Survey.largest_le.mp fits
  have all (r : Record N) (mem : r∈main) :
      (PrivateDescendantTagsCm.keys lower upper r.2).length≤M :=
    (keys_width _).trans (inside _ (List.mem_map_of_mem mem))
  clear fits inside
  induction main with
  | nil => simp [requests]
  | cons r rs ih =>
    have head := all r List.mem_cons_self
    have tail := ih (fun s hs=>all s (List.mem_cons_of_mem _ hs))
    change ((PrivateDescendantTagsCm.keys lower upper r.2)++(requests lower upper rs).flatten).length≤
      (r::rs).length*M
    simp only [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem quota {N : ℕ} {Ω : Type} [Fintype Ω] (mount : Ω→Mount N) (occurrence ordinal top lower columns M : ℕ)
    (main : List (Record N)) (narrow : Ω→List Certificate) (report : Ω→List Bool)
    (clear : ∀ a,¬LaterBandTargetLatchCm.missed (report a)) (resident : ∀ a,Resident (mount a))
    (cols : 0<columns) (inventory : main.length≤64*columns)
    (successful : 48*columns≤(MainOutcomeBitsCm.flags main).count true)
    (fits : Survey.largest (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main)≤M)
    (completed : ∀ a p,HistoryDemandClosureCm.MainOffered main p → lower<p → p≤top → covered (narrow a) p=true)
    (live : ∀ a p,p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main →
      ReachedAuxiliarySource.inPrimeInterval (mount a).field.S.base (mount a).field.S.first.parent p=true)
    (δ : ℝ) (nonnegative : 0≤δ)
    (badTail : ∀ p∈WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,avg (bad mount p)≤δ) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    avg (fun a=>
      avg (fun b : Book (mount a) ps=>if
        (SuccessfulDescendantMaskCm.mask main (table (mount a) ps occurrence ordinal (narrow a) (report a) b) lower hi).count true <
          32*columns ∧ ¬foundFactor (outcome (mount a) ps b) then (1:ℝ) else 0))≤
      4*(M:ℝ)*(δ+1/(budgetScale N:ℝ)) := by
  intro hi ps
  have margin : 0<16*columns := by omega
  have enough : 32*columns+16*columns≤(MainOutcomeBitsCm.flags main).count true := by omega
  apply (WideReachedErasurePoolCm.below mount occurrence ordinal top lower (32*columns) (16*columns)
    main narrow report clear resident margin enough completed live δ nonnegative badTail).trans
  let factor := δ+1/(budgetScale N:ℝ)
  have factorNonnegative : 0≤factor := add_nonneg nonnegative (by positivity)
  have qty := (occurrences main lower hi M fits).trans (Nat.mul_le_mul_right M inventory)
  have castQty : ((requests lower hi main).flatten.length:ℝ)≤64*(columns:ℝ)*M := by exact_mod_cast qty
  have den : (0:ℝ)<(16*columns:ℕ) := Nat.cast_pos.mpr margin
  apply (div_le_iff₀ den).mpr
  have charge := mul_le_mul_of_nonneg_right castQty factorNonnegative
  push_cast
  change ((requests lower hi main).flatten.length:ℝ)*factor≤4*(M:ℝ)*factor*(16*(columns:ℝ))
  nlinarith only [charge]

end WideReachedErasureQuotaCm

#print axioms WideReachedErasureQuotaCm.occurrences
#print axioms WideReachedErasureQuotaCm.quota
