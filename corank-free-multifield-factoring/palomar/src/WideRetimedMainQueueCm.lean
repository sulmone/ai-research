/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideAuxJobQueueCm
public import WideRelaxedAuxSourceCm

@[expose] public section

/-! Instantiate the actual high Main queue with the paid retimed
wide auxiliary callback. Its archived replies preserve the reached
word, high key, field occurrence and disjoint ordinal. -/
noncomputable section
namespace WideRetimedMainQueueCm

open BitTape BitXCode BitTape.Packing
open RelaxedDispatchCm (Mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open TreeIO (width tape)

set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

inductive Trace {N : ℕ} (c : Mount N) (addrW W algCost occurrence : ℕ) :
    ℕ → List ℕ → List T → Stream → List Bool → ℕ → Prop
  | done (i : ℕ) (fair : Stream) : Trace c addrW W algCost occurrence i [] [] fair [] 0
  | next {i p pending replies fair used tail unread total} {o : Outcome N Word}
      (fits : p.size≤W)
      (read : c.top p (used++unread) = some (o,unread))
      (fairHead : Draw.Covers fair 0 used)
      (rest : Trace c addrW W algCost occurrence (i+1) pending replies (Fair.drop used.length fair) tail total) :
      Trace c addrW W algCost occurrence i (p::pending) (WideAuxSignedCm.output occurrence i p o::replies)
        fair (used++tail)
        (WideAuxJobQueueCm.fee addrW i p (WideAuxSourceCm.mount c.field occurrence)
          (WideAuxSignedCm.output occurrence i p o) (WideRelaxedAuxSourceCm.price c W algCost occurrence i p o)+2+total)

theorem physical {N W addrW : ℕ} {c : Mount N} (ready : Mount.Ready c W)
    (algCost occurrence : ℕ)
    (reportBound : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * LateInternalGatePrices.genus R.child ≤ algCost)
    {i targets replies fair coins work} (trace : Trace c addrW W algCost occurrence i targets replies fair coins work) :
    WideAuxJobQueueCm.Trace WideRelaxedAuxSourceCm.block addrW (WideAuxSourceCm.mount c.field occurrence)
      i targets replies fair coins work := by
  induction trace with
  | done i fair => exact .done i fair
  | @next i p pending replies fair used tail unread total result fits read covered rest ih =>
    obtain ⟨actual, eq, go⟩ := WideRelaxedAuxSourceCm.run ready algCost reportBound occurrence i p fits read
    have same : used=actual := List.append_cancel_right eq
    subst actual
    exact .next go covered ih


end WideRetimedMainQueueCm

#print axioms WideRetimedMainQueueCm.physical
