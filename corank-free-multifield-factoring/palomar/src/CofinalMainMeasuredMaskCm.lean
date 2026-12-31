/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceErasureRateCm
public import MainMarkedExactReaderIterationCm

@[expose] public section

/-! Combine the normalized per-prime Main load moment with the actual
finite child harmonic failure. This pays the original rooted erasure mask. -/
noncomputable section
namespace CofinalMainMeasuredMaskCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (law fieldHeight degree)
open Wave3GMainRetimedIncidence (load rawLoss)
open MainMarkedLateTotalErasureCm (Key)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7900000

theorem priced (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n y b V P e' : ℕ},
      (bounds : e'≤topBits N) → ∀ (τ : ℕ→ℝ)
      (large : 64≤N.size) (env : 0<envSize (fieldHeight N)) (_deg : degree N=n+2)
      (_yp : y≤P)
      (_qQ : ∀ Q∈fieldPrimes (fieldHeight N),∀ q : Key B N e',q.val<Q)
      (_qV : ∀ q : Key B N e',q.val≤V/2)
      (_qN : ∀ q : Key B N e',¬q.val∣N)
      (_τ0 : ∀ p∈sourcePrimes P,0≤τ p)
      (f : ℕ→ℕ→FieldIncidences.Form (n+2))
      (_anchor : ∀ Q∈fieldPrimes (fieldHeight N),∀ r∈offsets (fieldHeight N),
        FieldIncidences.evaluation (f Q r) (r,Q) = (N:ℤ))
      (bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop),
        let L := law N B large env
        let moment := fun (q : Key B N e') (z : PhysicalRootedLaw.Tape×ZMod q.val) =>
          load y b (fieldHeight N) V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2
        let failures := fun q : Key B N e' => PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
          (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)
        (∀ q,PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f) (fun z=>(moment q z)^2)≤((D N)^C/q.val)^2) →
        (∑ q,failures q/q.val)≤(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
        L.mean (fun z=>rawLoss (fun q : Key B N e'=>q.val) bad n y b (fieldHeight N) V P
          z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2)≤(D N)^(-IntegerInputScales.B N) := by
  filter_upwards [MainTenSourceErasureRateCm.measured C,IntegerInputScales.geometry] with N paid geo
  intro B n y b V P e' bounds τ large env deg yp qQ qV qN τ0 f anchor bad L moment failures energy harmonic
  have charge := MainTenSourceErasureCm.lossBudget (fun q : Key B N e'=>q.val) bad τ large env deg
    yp qQ qV qN τ0 f anchor ((D N)^C) (Real.rpow_nonneg (zero_le_one.trans geo.1) _) energy
  exact charge.trans (paid B e' failures bounds harmonic)

end CofinalMainMeasuredMaskCm

#print axioms CofinalMainMeasuredMaskCm.priced
