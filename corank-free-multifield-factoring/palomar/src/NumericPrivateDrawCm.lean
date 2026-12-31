/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapePrivateDrawCode
import all BitTapePrivateDrawCode

@[expose] public section

/-! The original class sampler accepts a numerical raw-array horizon.
Use that exact horizon rather than a fixed older schedule for its precision. -/
noncomputable section
namespace NumericPrivateDrawCm

open BitTape

open BitXCode BitYCost
open BitYCarried (insideFee coinFee choiceFee entryFee kernelFee)
open BitYLast.Private (boxFee drawPrice fourFee)
open BitPrivateCachedOutput (drawLimits)
open KalaiBinaryClassCursor (accepted)
open BitYBackend (Rate)
open Filter
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

def limits (k N : ℕ) := drawLimits N (k)
def header (k N : ℕ) := T.pair (num N) (num (k))
def cursor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) := accepted rh grh N (limits k N)

abbrev body := BitTape.Private.DrawCode.body
abbrev code := BitTape.Private.DrawCode.code

def roots (k N : ℕ) := fourFee N (BitYLocal.setupFee N (limits k N))
  (BitYExact.cost N (limits k N))
  (BitYPick.price N (limits k N) (BitYLocal.selectFee N)) (BitYFilter.price N)

def onePrice (k N : ℕ) :=
  BitYClassBox.charged N (limits k N) (kernelFee N (entryFee N (roots k N))) +
    BitYClassProposal.cost N (limits k N)

def visits (k N : ℕ) :=
  BitYClassRetry.prep N k (onePrice k N) +
    BitYClassRetry.fee (onePrice k N) (limits k N).outer + 20

theorem root_law {k N : ℕ} (odd : Odd N) : BitYCarried.Inside N (limits k N) (roots k N) :=
  BitYCarried.prepared (BitYLocal.prepare_paid odd (limits k N))
    (BitYCarried.coin (BitYExact.exact_run N (limits k N))
      (BitYCarried.choice (BitYPick.paid N (limits k N) (BitYLocal.selectFee N)) (BitYFilter.paid N)))

theorem counted {k N : ℕ} (odd : Odd N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (w : List Bool) :
    ∃ z, Call code (.pair (header k N) (.bits w)) z (visits k N) ∧
      BitYClassRetry.Result (cursor rh grh k N w) z := by
  let ρ := TreeIO.frame body (.pair (header k N) (.bits w)) .nil
  have h := BitYCarried.kernel (BitYCarried.guard (root_law (k:=k) odd))
  have boxes := BitYClassBox.kernel_paid rh grh h ρ
  have attempts := BitYClassProposal.attempts boxes
  have n : Within (.fst (.fst .arg)) ρ (num N) 4 := Within.arg.left.left
  have f : Within (.snd (.fst .arg)) ρ (num (k)) 4 := Within.arg.left.right
  obtain ⟨F,load,go⟩ := BitYClassRetry.prepare rh grh n f attempts
  obtain ⟨z,run,result⟩ := go w
  have p := run.run load (Within.arg.right (ρ:=ρ))
  refine ⟨z,Call.body (p.mono ?_),result⟩
  unfold visits onePrice limits
  omega


end NumericPrivateDrawCm

#print axioms NumericPrivateDrawCm.counted
