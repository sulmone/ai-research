module

public import WideRelaxedAuxShapeCm
public import WideDirectDescentCm
public import WideAuxSignedCm
public import Batteries.Tactic.OpenPrivate
public import WideAuxSourceCm
import all WideAuxSourceCm
import all WideAuxSignedCm
import all CappedPrivateDescendantDemandCm

public section

/-! A numbered high Main demand opens its actual saved coefficient closure
through the direct separate-cutoff interpreter. The output retains both the
returned word and the signed replacement using the original field stamp. -/
noncomputable section
namespace WideDirectSourceCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state)
open BitTape.Private.Source (outTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open WideAuxSourceCm (input)
open WideAuxSignedCm (output fee close close_row close_other rule)
open FifthSignedSourceWord (RationalKey)
open private prepare from WideAuxSourceCm

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

variable {N W : ℕ} {c : Mount N}

def block := Suspend.step prepare close WideDirectDescentCm.engine

@[expose] def price (c : Mount N) (W algCost occurrence i p : ℕ) (o : Outcome N Word) :=
  WideAuxSignedCm.price c.field occurrence i p o (WideDirectDescentCm.price c W algCost)

theorem run (ready : WideDirectCoefficientCm.Ready c W) (algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → WideDirectDescentCm.reportUnit c W * LateInternalGatePrices.genus R.child ≤ algCost)
    (occurrence i p : ℕ) (fits : p.size ≤ W) {bits tail : List Bool} {o : Outcome N Word}
    (hit : c.top p bits=some (o,tail)) :
    ∃ used, bits=used++tail ∧
      block.Exec (state (input c.field occurrence i p) true) (state (output occurrence i p o) false)
        used (price c W algCost occurrence i p o) := by
  have begin : Call prepare (input c.field occurrence i p) (.pair (c.field.root p) (.bit true)) 30 := by
    apply Call.body
    exact (((Within.literal.mk Within.arg.right.right).mk
      (Within.arg.left.right.mk Within.literal)).mk Within.literal).mono (by decide)
  obtain ⟨used,suffix,_,ran⟩ := WideDirectDescentCm.run ready algCost reportBound p fits hit
  have done : Call close (.pair (outTree o) (input c.field occurrence i p))
      (.pair (output occurrence i p o) (.bit false)) (fee occurrence p o) := by
    cases o with
    | failed => exact close_other c.field occurrence i p .failed (by nofun)
    | factor d proper => exact close_other c.field occurrence i p (.factor d proper) (by nofun)
    | row w =>
      obtain ⟨a,rest,rat,shape,head,_,_⟩ := WideRelaxedAuxShapeCm.top c p hit
      subst w
      exact close_row c.field occurrence i p a rest rat head
  exact ⟨used,suffix,Suspend.go begin ran done⟩

end WideDirectSourceCm

#print axioms WideDirectSourceCm.run
