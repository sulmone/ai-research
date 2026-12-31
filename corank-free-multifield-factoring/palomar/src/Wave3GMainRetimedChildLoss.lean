/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedIncidence

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedChildLoss

open Filter Finset Real FifthIncoming FifthIncomingPublic FiniteExpectation
open Wave3GPrivateTenMainInputs (law fieldHeight degree sigma sigma_pos)
open Wave3GMainRetimedIncidence (rawLoss load pointwise)
open scoped Classical Topology BigOperators

set_option maxRecDepth 15000
set_option maxHeartbeats 4100000

/-- The weighted population of lost points in each reached parent band
is paid by marked child loads under the *same* retimed fresh-address
coefficient law. Only the upper estimate for those marked loads remains
an analytic premise. -/
theorem marked_loss {ι : Type*} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n y b V P : ℕ} {B : ℚ} (τ : ℕ→ℝ)
    (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N)) (deg : degree N=n+2)
    (yp : y ≤ P) (qQ : ∀Q ∈ fieldPrimes (fieldHeight N),∀i,q i < Q)
    (qV : ∀i,q i ≤ V/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p ∈ sourcePrimes P,0 ≤ τ p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀Q ∈ fieldPrimes (fieldHeight N),∀r ∈ offsets (fieldHeight N),
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    let L := law N B large env
    L.mean (fun z => rawLoss q bad n y b (fieldHeight N) V P z.1.1 z.1.2 τ (f z.1.1 z.1.2) z.2) ≤ 
      ∑ i,PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z => if bad i z.1.1.1 z.1.1.2 z.2 z.1.2 then
            load y b (fieldHeight N) V P τ f z.1.1.1 z.1.1.2 z.2 z.1.2 else 0) := by
  intro L
  unfold PhysicalRootedLaw.count
  rw [←L.mean_sum]
  apply L.mono
  intro z hz
  obtain ⟨address,word⟩ := mem_sigma.mp hz
  have hQ : z.1.1 ∈ fieldPrimes (fieldHeight N) := (mem_product.mp address).1
  have hr : z.1.2 ∈ offsets (fieldHeight N) := (mem_product.mp address).2
  have len : z.2.length=n+2 := by
    exact (LateMainSourceWordSupport.word (sigma_pos B large) ((by decide : 0 < 64).trans_le large)
      (degree N) word).1.trans deg
  exact pointwise q bad τ hQ hr yp (qQ _ hQ) qV qN τ0 (f _ _) (anchor _ hQ _ hr) z.2 len

end Wave3GMainRetimedChildLoss

#print axioms Wave3GMainRetimedChildLoss.marked_loss
