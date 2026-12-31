/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairCells
public import Wave3GMainFloorCalibration
import all OriginalMainPhysicalVolume

@[expose] public section

noncomputable section
namespace Wave3GMainFloorPreparedCells

open Filter Real IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open PhysicalPointTest SignedCellTransport PositiveRetainedRectangle SignedPhysicalPlane SignedPhysicalScore
open PhysicalArithmeticRectangle
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology

open private sideRef from OriginalMainPhysicalVolume

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

/-- The verified RH/GRH phase and radial comparison are uniform in the
actual retimed integer field parameters. A local cell requires its
native divided saddle and width certificates. -/
theorem prepare (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0 < ω) :
    ∃ J : ℝ,0 ≤ J ∧ ∀ (v T vr u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
      ∀ (e e' d h k K : ℕ) (kp : 0 < k) (w : Window k)
        (m : Mode e e' ω ω0) (c : Cell w h K e') (outer R δ : ℝ),
      0 < outer → 0 < h → 0 < K → h ≤ N → K ≤ N → c.ask=m.ask →
      let Y := levelY e'
      let r := exp (-(printedMeshCost N 100 d))
      let X := ⌊outer⌋₊
      let S := 32*257*L N
      (47/50:ℝ)*H N ≤ Y → Y ≤ workScale N → (1:ℝ) ≤ d → (d:ℝ) ≤ 2048*rootScale N →
      (∀ p : ℕ,0 < p → p ≤ 2^e → log (p:ℝ) ≤ 7*Y) →
      (∀ p : ℕ,0 < p → p ≤ 2^e → 0 < c.x ∧
        rootScale N ≤ 10*FixedContentBand.index e' c.x p ∧
        FixedContentBand.index e' c.x p ≤ 3*rootScale N ∧
        exp (-(966/1000:ℝ)*H N) ≤ FixedContentBand.dens e' c.x p) →
      (∀ p ∈ parents m.ask h,p ≤ c.x ∧
        rootScale N ≤ 10*FixedContentBand.index e' X p ∧
        FixedContentBand.index e' X p ≤ 3*rootScale N) →
      outer/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (c.x:ℝ) → (c.x:ℝ) ≤ outer →
      r/4 ≤ (w.len:ℝ)/c.x → (w.len:ℝ)/c.x ≤ 2*r → log (K:ℝ) ≤ 10*Y →
      rootScale N*Y ≤ 2048*log ((w.len:ℝ)/w.period) → workScale N/2048 ≤ c.debt →
      spread w ≤ δ → |coordStart kp w|+δ ≤ R →
      Nonempty (Prepared (h:=h) (K:=K) w kp m.ask N Y (maxTilt 2048) J (power 2048) 2 v T vr u₀ R δ S P₀ X) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨J,J0,phase⟩ := Wave3GMainFloorCalibration.retainedParameters rh cg 100 ω (by norm_num) ω0
  refine ⟨J,J0,?_⟩
  intro v T vr u₀ P₀
  filter_upwards [phase v T u₀ P₀,Wave3GMainFloorCalibration.radialFromIndices 256 vr (by norm_num)] with N ready radial
  intro e e' d h k K kp w m c outer R δ xp hp Kp hN KN same Y r X S yL yU dl du
    parentLog pointDensity parentIndex near far rL rU KL debt long spread' window
  obtain ⟨lower,_,⟨PH⟩⟩ := ready e e' d h k K w m c hp Kp hN KN same yL yU dl du
    parentLog pointDensity rL rU KL debt long
  have ref : RadialReferenceCharge.admitted m.ask vr (log ((X:ℝ)/c.x)) S X c.x h := by
    apply sideRef m vr S
    intro p pm
    obtain ⟨cap,low,up⟩ := parentIndex p pm
    have rp := (m.parentBounds pm).1
    have px := rp.trans_le cap
    simpa only [S,X,show (256:ℝ)+1=257 by norm_num] using
      radial e' c.x p outer xp px rp cap yL yU low up near far
  exact ⟨⟨_,c,same,lower,PH,ref,spread',window⟩⟩

end Wave3GMainFloorPreparedCells

#print axioms Wave3GMainFloorPreparedCells.prepare
