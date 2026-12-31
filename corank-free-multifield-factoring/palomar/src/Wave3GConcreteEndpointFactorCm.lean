/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateChronological
public import BitTapePrivateEndpoint
public import KalaiCompositeRow
public import Wave3GConcreteEarlySlotImpliesCm
import all PrivateChronological
import all BitTapePrivateEndpoint
import all KalaiCompositeRow

@[expose] public section

/-! Connect `BitTape.Private.Endpoint.result seed draw = .factor d` to
`¬ IsUnit (draw.a : ZMod N)` or `¬ IsUnit (endpoint.a : ZMod N)`. -/
noncomputable section
namespace Wave3GConcreteEndpointFactorCm

open BitTape KalaiClassLaw KalaiCompositeRow
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- If `BitTape.Private.Endpoint.result I J = .factor d`, then either `J.a`
or the reduced endpoint's `a` is not a unit modulo `N`. -/
theorem endpoint_factor_nonunit {N : ℕ} (I J : Reduced N) {d : ℕ}
    (hf : BitTape.Private.Endpoint.result I J = .factor d) :
    ¬ IsUnit (J.a : ZMod N) ∨
      ¬ IsUnit ((PrivateCanonicalProduct.PairCode.reduce (KalaiClassLaw.disc N)
        (.ofAccepted I) (.ofAccepted J)).1.a : ZMod N) := by
  unfold BitTape.Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at hf
  cases h1 : PrivateChronological.guard N (PrivateCanonicalProduct.PairCode.ofAccepted J).a with
  | some g =>
    exact Or.inl (PrivateChronological.guard_factor h1).2
  | none =>
    rw [h1] at hf
    dsimp only at hf
    cases h2 : PrivateChronological.guard N
        (PrivateCanonicalProduct.PairCode.reduce (KalaiClassLaw.disc N)
          (.ofAccepted I) (.ofAccepted J)).1.a with
    | some g =>
      exact Or.inr (PrivateChronological.guard_factor h2).2
    | none =>
      rw [h2] at hf
      cases hf

/-- If `BitTape.Private.Endpoint.result I J = .accepted r`, then both `J.a`
and the reduced endpoint's `a` are units modulo `N`. -/
theorem endpoint_accepted_units {N : ℕ} (I J : Reduced N) {r : PrivateChronological.Row N}
    (ha : BitTape.Private.Endpoint.result I J = .accepted r) :
    IsUnit (J.a : ZMod N) ∧
      IsUnit ((PrivateCanonicalProduct.PairCode.reduce (KalaiClassLaw.disc N)
        (.ofAccepted I) (.ofAccepted J)).1.a : ZMod N) := by
  unfold BitTape.Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at ha
  cases h1 : PrivateChronological.guard N (PrivateCanonicalProduct.PairCode.ofAccepted J).a with
  | some g =>
    rw [h1] at ha; cases ha
  | none =>
    rw [h1] at ha
    dsimp only at ha
    cases h2 : PrivateChronological.guard N
        (PrivateCanonicalProduct.PairCode.reduce (KalaiClassLaw.disc N)
          (.ofAccepted I) (.ofAccepted J)).1.a with
    | some g =>
      rw [h2] at ha; cases ha
    | none =>
      exact ⟨PrivateChronological.guard_succeeds.mp h1,
        PrivateChronological.guard_succeeds.mp h2⟩

end Wave3GConcreteEndpointFactorCm

#print axioms Wave3GConcreteEndpointFactorCm.endpoint_factor_nonunit
#print axioms Wave3GConcreteEndpointFactorCm.endpoint_accepted_units
