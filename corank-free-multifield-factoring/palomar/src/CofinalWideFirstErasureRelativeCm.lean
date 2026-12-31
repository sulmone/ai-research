/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstErasureLawCm

@[expose] public section

/-! Integrate the Wide-first debit on earlier admitted public leaves.
The actual finite field and suffix law remains the original one. -/
noncomputable section
namespace CofinalWideFirstErasureRelativeCm

open BitTape
open FiniteExpectation
open FairStoppedSuffix FairStoppedSuffix.Reader
open RelaxedDispatchCm (Mount)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open CappedPrivateDescendantDemandCm (Record)
open CofinalWideFirstErasureCm (Leaf charged)
open CofinalWideFirstErasureLawCm (debit)
open CofinalIdealWinningFloorCm (readEvent read_mass)
open PrivateVirtualUniform (indicator prob)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 5300000

def stage {N : ℕ} (fields : Reader (Option (Mount N))) (main : List (Record N))
    (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : Mount N → List (Outcome N Word) → Reader Leaf) : Reader Prop :=
  fields.bind fun answer =>
    match answer with
    | none => .done False
    | some c => charged c main occurrence ordinal lower top hi want ps (next c)

theorem exact_field {N : ℕ} {X : Type} (law : Law X) (observe : X → Option (Mount N))
    (fields : Reader (Option (Mount N)))
    (same : ∀ pay, fields.mean pay = law.mean (fun x => pay (observe x)))
    (main : List (Record N)) (occurrence ordinal lower top hi want : ℕ) (ps : List ℕ)
    (next : Mount N → List (Outcome N Word) → Reader Leaf) :
    (stage fields main occurrence ordinal lower top hi want ps next).mean indicator =
      law.mean (debit observe main occurrence ordinal lower top hi want ps (fun _ => next)) := by
  unfold stage
  rw [Reader.mean_bind, same]
  apply law.congr
  intro x _
  cases h : observe x with
  | none => simp [debit, h, Reader.mean, indicator]
  | some c => simp only [debit, h]

def chargedAdmitted {X : Type} (before : Reader X) (next : X → Reader Prop)
    (admit : X → Prop) : Reader Prop :=
  before.bind fun x => (next x).bind fun short => .done (admit x ∧ short)

/-- Transfer the per-leaf quota to the same finite public word used
by the earlier admission decision and by the post-Narrow count. -/
theorem finite {X : Type} (before : Reader X) (next : X → Reader Prop) (admit : X → Prop)
    (price : ℝ) (fuel : ℕ)
    (beforeFits : before.depth ≤ fuel)
    (combinedFits : (chargedAdmitted before next admit).depth ≤ fuel)
    (paid : ∀ x, admit x → (next x).mean indicator ≤ price) :
    prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
      readEvent (chargedAdmitted before next admit) (fun p => p) (List.ofFn w)) ≤
      price * prob (fun w : CofinalIdealWinningFloorCm.Word fuel =>
        readEvent before admit (List.ofFn w)) := by
  rw [read_mass _ _ _ combinedFits, read_mass _ _ _ beforeFits]
  change (chargedAdmitted before next admit).mean indicator ≤
    price * before.mean (fun a => indicator (admit a))
  exact CofinalIdealWinningFloorCm.conditional_stage before next admit (fun _ short => short) price paid

end CofinalWideFirstErasureRelativeCm

#print axioms CofinalWideFirstErasureRelativeCm.exact_field
#print axioms CofinalWideFirstErasureRelativeCm.finite
