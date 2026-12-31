module

public import WideReachedTrialLawCm

@[expose] public section

/-! Debit the actual mounted wide frame after certifying the reached
rational carrier, ordinary algebraic count, and clean child reports. -/
noncomputable section
namespace WideReachedFrameDebitCm

open Filter Finset FifthIncoming
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FairStoppedSuffix (Reader)
open ReachedProductMeanDraft (avg)
open RelaxedDispatchCm (Mount)
open BitAuxiliaryNumberSchedule (Frame)
open AuxiliaryExecutedFrame (Mode)
open WideReachedTrialLawCm (domain code once)
open WideReachedFrameQuotaCm (Prices)
open RoutedSourceTransaction (GateBounds)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3900000

variable {N : ℕ} {C : Type}

theorem debit (c : Mount N) (R : Frame) (m : Mode) (rows : List Frame)
    (positive : 0 < m.prime) (hq : c.field.Q ∈ fieldPrimes c.field.S.height)
    (hr : c.field.r ∈ offsets c.field.S.height) (box : 16 ≤ c.field.S.height * R.width)
    (invPos : 0 < c.field.S.inverse) [Fintype C] [Nonempty C]
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (book : ∀ q : ℕ, ZMod q → C → Outcome N Word)
    (childLaw : ∀ q s (pay : Outcome N Word → ℝ), (child q s).mean pay = avg (fun t => pay (book q s t)))
    {P Z K : Finset FieldIncidences.Point} (rD : P ⊆ domain c R m) (zR : Z ⊆ P) (kZ : K ⊆ Z)
    (gates : GateBounds (code c R m book) P Z K) (paid : Prices c.field.S.inverse (domain c R m) P Z K) :
    (RelaxedTerminalReaderCm.frameReader (c.job R m rows) m c.field.rh c.field.grh child c.field.raw c.field.alg
      (BitTape.Public.Field.cand N)).mean (fun o => if o.failedFlag then 1 else 0) ≤
      1/(MainInternalDepthFirst.budgetScale N : ℝ) :=
  WideReachedFrameQuotaCm.debit _ m _ _ child c.field.S.inverse invPos (code c R m book)
    (once c R m rows positive hq hr box child book childLaw) gates rD zR kZ paid

end WideReachedFrameDebitCm

#print axioms WideReachedFrameDebitCm.debit
