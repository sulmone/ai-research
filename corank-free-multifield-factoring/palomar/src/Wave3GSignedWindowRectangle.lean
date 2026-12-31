/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSeparatePhases
public import PhysicalArithmeticRectangle
import all PhysicalArithmeticRectangle

@[expose] public section

noncomputable section
namespace Wave3GSignedWindowRectangle

open Finset Real
open PhysicalSignedCell PhysicalArithmeticRectangle SignedCellTransport
open scoped Classical
set_option maxHeartbeats 2800000

/-- Signed two-point cancellation on any actual pair of rectangular
windows with separately certified phase content. The two windows
may have different stripped steps and different content moduli.
The covariance is supplied by their actual projected Gaussian law. -/
theorem actual (grh : CharacterAbel.GRH) :
    ∃C : ℝ, 0≤C ∧ ∀(k hL KL hR KR yL yR aL bL aR bR : ℕ) (kp : 0<k)
    (x y : Window k) (l : Bounds x hL KL yL) (r : Bounds y hR KR yR)
    (ρ τ R δ : ℝ), |ρ|≤1 → 0<τ → τ≤1 →
    0<KL → 0<KR → KL∣k → KR∣k → bL.Coprime KL → bR.Coprime KR →
    let keyL := SignedPhases.key aL bL KL
    let keyR := SignedPhases.key aR bR KR
    let η := 2*(Real.pi*(10*R*δ/τ^2))
    let S := 9*(sqrt l.energy*sqrt r.energy+l.error C*r.peak+l.peak*r.error C+l.error C*r.error C)
    0≤l.eps → l.eps<1 → 0≤r.eps → r.eps<1 → η<1 →
    spread x≤δ → spread y≤δ → |coordStart kp x|+δ≤R → |coordStart kp y|+δ≤R →
    (∀j∈Finset.range k,(x.residue (Window.tag kp j)).gcd KL=keyL j) →
    (∀j∈Finset.range k,(y.residue (Window.tag kp j)).gcd KR=keyR j) →
    let H := points kp x y
    let W := G x y ρ τ
    let f := F x y l.residual r.residual
    |∑p∈H,W p*f p|≤((S+η*(l.absolute C*r.absolute C))/(1-η))*∑p∈H,W p := by
  obtain ⟨C,cz,estimate⟩ := Bounds.source grh
  refine ⟨C,cz,?_⟩
  intro k hL KL hR KR yL yR aL bL aR bR kp x y l r ρ τ R δ pr tp t1
    KLp KRp divL divR copL copR keyL keyR η S eL sL eR sR small xs ys xr yr keyEqL keyEqR H W f
  have left j := estimate _ _ _ _ kp x l eL sL j
  have right j := estimate _ _ _ _ kp y r eR sR j
  have lc (j) (hj : j∈range k) :
      |PhasePooling.average ((x.side kp).points j) l.residual-l.profile (keyL j)|≤l.error C ∧
      |l.profile (keyL j)|≤l.peak := by
    rw [←keyEqL j hj]
    exact ⟨(left j).1,(left j).2.1⟩
  have rc (j) (hj : j∈range k) :
      |PhasePooling.average ((y.side kp).points j) r.residual-r.profile (keyR j)|≤r.error C ∧
      |r.profile (keyR j)|≤r.peak := by
    rw [←keyEqR j hj]
    exact ⟨(right j).1,(right j).2.1⟩
  have lm (j) (_hj : j∈range k) := (left j).2.2
  have rm (j) (_hj : j∈range k) := (right j).2.2
  have δ0 := (div_nonneg (Nat.cast_nonneg x.len) x.wp.le).trans xs
  have coord (z : Window k) (spreadBound : spread z≤δ) (centerBound : |coordStart kp z|+δ≤R)
      (j m : ℕ) (inside : m∈(z.side kp).points j) :
      |(z.side kp).coordinate m|≤R ∧ |(z.side kp).coordinate m-coordStart kp z|≤δ := by
    have mv := (variation kp z j m inside).trans spreadBound
    refine ⟨?_,mv⟩
    have tri := abs_sub_le ((z.side kp).coordinate m) (coordStart kp z) 0
    simp only [sub_zero] at tri
    linarith only [tri,mv,centerBound]
  have l0 : 0≤l.absolute C :=
    (PhysicalPhaseBudget.positive _ _ (fun z => abs_nonneg (l.residual z))).trans (lm 0 (mem_range.mpr kp))
  apply localSum
  exact Wave3GSeparatePhases.signedGaussianCell aL bL KL aR bR KR k KLp KRp kp divL divR copL copR
    (x.side kp) (y.side kp) l.residual r.residual l.profile r.profile
    (l.error C) (r.error C) l.peak r.peak (l.absolute C) (r.absolute C)
    ρ τ R δ (coordStart kp x) (coordStart kp y) pr tp t1 (by linarith only [xr,δ0])
    (by linarith only [yr,δ0]) l0 small lc rc lm rm
    (fun j _ m hm => coord x xs xr j m hm) (fun j _ m hm => coord y ys yr j m hm)

end Wave3GSignedWindowRectangle

#print axioms Wave3GSignedWindowRectangle.actual
