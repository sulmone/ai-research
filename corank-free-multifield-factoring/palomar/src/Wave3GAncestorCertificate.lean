/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedSignedScore

@[expose] public section

noncomputable section
namespace Wave3GAncestorCertificate

open Filter Real IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale)
open OriginalUniformCellGeometry PhysicalSignedPartition Wave3GAncestorWindows
open Wave3GProjectedGridIntegral Wave3GProjectedSignedScore
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

/-- A primitive second point makes its slope coefficient a unit
modulo the determinant of the two rational points. -/
theorem slopeUnit (a b A B s t S T : ℤ) (first : s*a+t*b=1) (second : S*A+T*B=1) :
    (PairGeometry.slope s t A B).natAbs.Coprime (PairGeometry.det a b A B).natAbs := by
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨S*a+T*b,-S*t+T*s,?_⟩
  unfold PairGeometry.slope PairGeometry.det
  linear_combination (S*A+T*B)*first+second

theorem slopePowerUnit (a b A B s t S T : ℤ) (first : s*a+t*b=1) (second : S*A+T*B=1) (n : ℕ) :
    ((PairGeometry.slope s t A B)^n).natAbs.Coprime (PairGeometry.det a b A B).natAbs := by
  rw [Int.natAbs_pow]
  exact (slopeUnit a b A B s t S T first second).pow_left n

/-- The prepared reflected windows give the exact two-sided
Gaussian cancellation certificate. The same fixed grid and the
same scalar residual are used at every partner's determinant. -/
theorem construct (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃J : ℝ, 0≤J ∧ ∀(v T vr u₀ : ℝ) (P₀ : ℕ), ∀ᶠ N : ℕ in atTop,
    ∀ (e k h degree : ℕ) (kp : 0<k) (_ : 0<h)
      (stride intercept slope : ℤ) (_ : h=stride.natAbs)
      (width center : ℝ) (_ : 0<width),
      let X := 8*(N.size:ℝ)^11*width
      let Y := levelY e
      let r := exp (-(printedMeshCost N 100 (degree:ℝ)))
      let b := X/(((2^e:ℕ):ℝ)^(256:ℝ))
      |center|≤X → 2≤X → (1/2:ℝ)*H N≤Y → Y≤workScale N →
      (1:ℝ)≤degree → (degree:ℝ)≤2048*rootScale N →
      h≤N → k≤N → log (k:ℝ)≤10*Y → intercept.natAbs.Coprime h → slope.natAbs.Coprime k →
      (workScale N+rootScale N*Y)/10≤15*log X-33*log ((h*k:ℕ):ℝ) →
      (∀x : ℕ,b/2≤x → (x:ℝ)≤X →
        let u := FixedContentBand.index e x 1
        0<x ∧ rootScale N≤10*u ∧ u≤3*rootScale N ∧
          exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e x 1) →
      ∃G : Mesh (h*k) X r b,
        ∃c : GridCertificate (h:=h) kp (.ordinary (e:=e)) N ⌊X⌋₊ Y (maxTilt 2048) J (power 2048) 2
          v T vr u₀ (32*(N.size:ℝ)^11) (16*(N.size:ℝ)^11*r) (32*257*L N) P₀,
        c.grid=G.grid ∧ c.axis.center=center ∧ c.axis.width=width ∧
        (∀t,c.axis.origin t=intercept+stride*(slope*(t.val:ℤ))) ∧
        ∀i,8≤(c.windows i).u ∧ rootScale N≤10*(c.windows i).u := by
  obtain ⟨J,J0,prep⟩ := Wave3GPreparedBulkAxis.prepared rh grh
  refine ⟨J,J0,?_⟩
  intro v T vr u₀ P₀
  filter_upwards [prep v T vr u₀ P₀] with N ready
  intro e k h degree kp hp stride intercept slope hEq width center wp X Y r b
    centerCap Xbig Ylo Yhi degLo degHi hn kn logK unit slopeUnit spectral endpoints
  obtain ⟨K,Kp,kd,cop,G,preps⟩ := ready e k h degree kp hp stride intercept slope hEq width center wp
    centerCap Xbig Ylo Yhi degLo degHi hn kn logK unit spectral endpoints
  have both : (stride*slope).natAbs.Coprime K := by
    rw [Int.natAbs_mul,←hEq]
    exact cop.mul_left (slopeUnit.of_dvd_right kd)
  let ax : Coordinate k (h*k) := ⟨fun t => intercept+stride*(slope*(t.val:ℤ)),Nat.mul_pos hp kp,
    center,width,wp⟩
  let start := (intercept:ZMod K).val
  let step := ((stride*slope:ℤ):ZMod K).val
  have phase (i : Slot G.grid) := independentKey kp hp Kp kd stride intercept slope G.grid i width center wp both
  let dummy : Slot G.grid := (⟨0,G.nonempty⟩,true)
  let c : GridCertificate (h:=h) kp (.ordinary (e:=e)) N ⌊X⌋₊ Y (maxTilt 2048) J (power 2048) 2
      v T vr u₀ (32*(N.size:ℝ)^11) (16*(N.size:ℝ)^11*r) (32*257*L N) P₀ :=
    ⟨hp,ax,G.grid,K,Kp,start,step,(phase dummy).1,kd,
      fun i => (phase i).2,fun i => Classical.choose (preps i)⟩
  exact ⟨G,c,rfl,rfl,rfl,(fun _ => rfl),fun i => Classical.choose_spec (preps i)⟩

end Wave3GAncestorCertificate

#print axioms Wave3GAncestorCertificate.slopePowerUnit
#print axioms Wave3GAncestorCertificate.construct
