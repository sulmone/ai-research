/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidBook

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidTransfer

open Filter Finset
open scoped Classical Topology
open Wave3GPrivateTenPaidScan
open Wave3GPrivateTenPaidCapture
open Wave3GPrivateTenPaidBook (Book unsafeOn)
open Wave3GPrivateTenMask (Mask represented)
open MainPrivateScreenReports (initial)
open KalaiClassLaw

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def DescendantTape {N : ℕ} {B : ℚ} {Row : Type*} (mask : Mask N) (descend : Callback N Row) :
    {n : ℕ} → (Fin n→Reduced N) → Book N B n → List (Reduced N) → Prop
  | 0, _, _, _ => True
  | _+1, data, tape, history =>
    (let z := data 0
     z∈represented mask → ∀ cert,
       MainPrivateQuotaRun.usable (descend history z
         (along order (initial z.a z.positive) (tape 0)) cert)) ∧
    DescendantTape mask descend (fun i=>data i.succ) (fun i=>tape i.succ) (data 0::history)

private theorem good_tape {N : ℕ} {B : ℚ} {Row : Type*} (mask : Mask N)
    (descend : Callback N Row) :
    ∀ {n : ℕ} (data : Fin n→Reduced N) (g : Book N B n) (history : List (Reduced N)),
    (∀ i,¬unsafeOn mask data g i) → DescendantTape mask descend data g history →
      GoodTape descend (·∈represented mask) data g history := by
  intro n
  induction n with
  | zero => intro data g history safe desc; exact trivial
  | succ n ih =>
    intro data g history safe desc
    change (data 0∈represented mask → GoodSlot descend history (data 0) (g 0)) ∧
      GoodTape descend (·∈represented mask) (fun i=>data i.succ) (fun i=>g i.succ) (data 0::history)
    constructor
    · intro rep
      have ok : safeAlong order (initial (data 0).a (data 0).positive) (g 0) :=
        Classical.byContradiction (fun h=>safe 0 ⟨rep,h⟩)
      exact ⟨ok,desc.1 rep⟩
    · exact ih _ _ _ (fun i=>safe i.succ) desc.2

/-- Once visit counters and the raw row quota are certified, the only
numerical impediment is the explicitly priced book event. Good reached
descendants remain a separate premise on the actual callback. -/
theorem capture_from_book :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {Row : Type} (mask : Mask N),
      ∀ {n : ℕ} (caps : Counts) (need : ℕ) (descend : Callback N Row)
      (data : Fin n→Reduced N) (tapes : Book N B n),
      (¬∃ i,unsafeOn mask data tapes i) → DescendantTape mask descend data tapes [] →
      ArrayReserve caps (fun _=>0) data →
      need≤MainPrivateQuotaRun.count (·∈represented mask) data →
      productive need (run caps need descend n data tapes [] (fun _=>0) []) := by
  filter_upwards [represented_capture] with N capture
  intro B Row mask n caps need descend data tape good desc reserve enough
  exact capture mask caps need descend data tape
    (good_tape mask descend data tape [] (fun i h=>good ⟨i,h⟩) desc) reserve enough

end Wave3GPrivateTenPaidTransfer

#print axioms Wave3GPrivateTenPaidTransfer.capture_from_book
