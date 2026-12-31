/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGuardedIdealCRTCm

@[expose] public section

/-! The comparison receipt reads the actual checked Compact output.
The remaining tape slots play no role in the finite fibre law. -/
noncomputable section
namespace CofinalNativeCRTOutputCm

open BitTape
open FairStoppedSuffix (Reader)
open KalaiCompositeRow (Classes)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedBandPrivateDriverCm (Tape compactAt)
open ReachedNarrowCRTFibreCm (wins)
open ReachedNarrowCRTPhysicalCm (Receipt)
open CofinalIdealWinningFloorCm (leaf)
open CofinalGuardedIdealCRTCm (View Sample)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6400000

private theorem compact_injective : Function.Injective compactAt := by
  intro a b h
  cases h
  rfl

def mount (s : Store Compact.Stack Cell) : Store Tape Cell :=
  fun p=>if found : ∃ i,compactAt i=p then s found.choose else []

theorem mounted (s : Store Compact.Stack Cell) (i : Compact.Stack) :
    mount s (compactAt i)=s i := by
  have atPort : ∃ slot,compactAt slot=compactAt i := ⟨i,rfl⟩
  unfold mount
  rw [dite_eq_left atPort,compact_injective atPort.choose_spec]

theorem winner (s : Store Compact.Stack Cell) :
    wins (mount s) ↔ s .flag=[.bit true] := by
  rw [wins,mounted]

variable {u v n fuel budget : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]

def view {Public : Type}
    (visible : Classes u v→Draws u v n→Reader Public)
    (ready : Classes u v→Draws u v n→Public→Prop)
    (actual : Classes u v→Draws u v n→Public→Store Compact.Stack Cell)
    (fits : ∀ start ends,(visible start ends).depth≤fuel)
    (deposit : ∀ start ends,∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,ready start ends a → Nonempty (Receipt start ends budget
        (fun t=>mount (actual start (fun i=>(t i).val) a)))) : View u v n fuel budget where
  Public := Public
  visible := visible
  ready := ready
  answer := fun start data a=>mount (actual start data a)
  fits := fits
  receipt := deposit

theorem returned {Public : Type}
    (visible : Classes u v→Draws u v n→Reader Public)
    (ready : Classes u v→Draws u v n→Public→Prop)
    (actual : Classes u v→Draws u v n→Public→Store Compact.Stack Cell)
    (fits : ∀ start ends,(visible start ends).depth≤fuel)
    (deposit : ∀ start ends,∀ [Nonempty (Wave3GCRTEndpointCertificate.Fibre start ends)],
      ∀ a,ready start ends a → Nonempty (Receipt start ends budget
        (fun t=>mount (actual start (fun i=>(t i).val) a))))
    (x : Sample u v n fuel) :
    (view visible ready actual fits deposit).returned x ↔
      leaf visible (fun start t a=>actual start t a .flag=[.bit true]) x := by
  have observed : (fun start t a=>wins (mount (actual start t a))) =
      (fun start t a=>actual start t a .flag=[.bit true]) := by
    funext start t a
    exact propext (winner (actual start t a))
  unfold View.returned view
  change leaf visible (fun start t a=>wins (mount (actual start t a))) x ↔ _
  rw [observed]

end CofinalNativeCRTOutputCm

#print axioms CofinalNativeCRTOutputCm.mounted
#print axioms CofinalNativeCRTOutputCm.returned
