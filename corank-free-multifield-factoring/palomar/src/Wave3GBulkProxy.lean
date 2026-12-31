/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkSiteRates
public import Wave3GProjectedProxy

@[expose] public section

noncomputable section
namespace Wave3GBulkProxy

open Real Filter IntegerInputScales OriginalUniformSignedScales OriginalUniformCellGeometry
open FieldIncidences PhysicalPointTest Wave3GBulkCandidate Wave3GBulkCoupled
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 15500

def residual (n N e h : ℕ) (X : ℝ) : ℕ→ℝ :=
  let r := exp (-(printedMeshCost N 100 ((n+3:ℕ):ℝ)))
  let b := X/(((2^e:ℕ):ℝ)^(256:ℝ))
  SinglePointResidual.read (.ordinary (e:=e)) h N (radialCount X r b) 2 X r

def proxy (n N e h : ℕ) (X : ℝ) (m : ℕ) : ℝ :=
  (test (.ordinary (e:=e))).read m-residual n N e h X m

/-- The same canonical radial proxy works for every partner of a
retained site and is centered on its physical smooth reference. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q e : ℕ} (f : Form (n+3)) (v w : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (c : Fin (n+3)→ℤ),
    Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp →
    ((n+3:ℕ):ℝ)≤2048*rootScale N →
    (1/2:ℝ)*H N≤levelY e → 2*levelY e≤workScale N →
    Priced (Q:=Q) (r:=r) f v w q N e c →
    let h := (signedStep (Q:=Q) (r:=r) f v w q c).natAbs
    let X := radius (Q:=Q) (r:=r) f v w q N c
    let d := density (Q:=Q) (r:=r) f v w q N e c
    let b := X/(((2^e:ℕ):ℝ)^(256:ℝ))
    (∀x : ℕ,b/2≤x → (x:ℝ)≤X →
      0<x ∧ rootScale N≤10*FixedContentBand.index e x 1 ∧ FixedContentBand.index e x 1≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e x 1) →
    (∀m,0≤proxy n N e h X m ∧ proxy n N e h X m≤exp (9000*L N)*d) ∧
    (∀m,|residual n N e h X m|≤1) ∧
    (∀m,¬OriginalMainScalarTypical.bad N h X m →
      |proxy n N e h X m-d|≤OriginalMainProxyConcentration.error N/4*d) := by
  obtain ⟨J,_,certificate⟩ := Wave3GAncestorCertificate.construct rh grh
  obtain ⟨T,_,typical⟩ := Wave3GProjectedProxy.typical rh J
  obtain ⟨vr,cap⟩ := Wave3GProjectedProxy.cap rh
  filter_upwards [certificate 1 T vr 1 1,typical,cap,Wave3GProjectedTailPrice.price,
    timeTop.eventually_ge_atTop 0,geometry] with N cert typical cap tail H0 geo
  intro n Q r q e f v w vb vp c site dCap Ylo Yhi priced h X d b endpoints
  let a := start (Q:=Q) (r:=r) f v w q c
  let s := signedStep (Q:=Q) (r:=r) f v w q c
  let W := halfWidth (Q:=Q) (r:=r) f v w q N c
  let ctr := Wave3GBulkCoupled.center (Q:=Q) (r:=r) f v w q c
  let r0 := exp (-(printedMeshCost N 100 ((n+3:ℕ):ℝ)))
  have H0' : 0≤4*H N := mul_nonneg (by norm_num) H0
  have Y0 : 0≤levelY e := (mul_nonneg (by norm_num) H0).trans Ylo
  have Yw : levelY e≤workScale N := by linarith only [Y0,Yhi]
  have d1 : (1:ℝ)≤(n+3:ℕ) := Nat.one_le_cast.mpr (by omega)
  have cost : 0≤printedMeshCost N 100 ((n+3:ℕ):ℝ) := by
    unfold printedMeshCost
    have l := log_nonneg geo.1
    have p : 0≤log (100*((n+3:ℕ):ℝ)) := log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) d1)
    have B0 : 0≤B N := by unfold B;positivity
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) B0) l) p)
      (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (sq_nonneg _))
  have r1 : r0≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr cost)
  have spec := (priced.spectral 1 1 (by decide) zero_lt_one le_rfl
    (by simpa only [Nat.cast_one,div_one,log_one] using H0')).2
  obtain ⟨huge,X2,cover,_,_,_,_,_,_,_⟩ := tail h 1 e site.stepPos (by decide) W ctr 1 site.widthPos
    zero_lt_one Ylo site.centerCap (by rw [log_one];linarith only [H0]) spec
  have cap0 : |ctr|≤X := cover.trans' (le_add_of_nonneg_right (mul_nonneg (by positivity) site.widthPos.le))
  obtain ⟨G,g,same,_,_,_,indices⟩ := cert e 1 h (n+3) (by decide) site.stepPos s a 1 rfl W ctr site.widthPos
    cap0 X2 Ylo Yw d1 dCap priced.strideBound (site.stepPos.trans_le priced.strideBound)
    (by simpa only [Nat.cast_one,log_one] using mul_nonneg (by norm_num : (0:ℝ)≤10) Y0)
    site.startUnit.symm (by simp) spec endpoints
  have proxyEq : Wave3GProjectedProxy.proxy g=proxy n N e h X := by
    rw [Wave3GProjectedProxy.proxy_at_radius g G same]
    rfl
  have residEq : g.residual=residual n N e h X := by
    rw [Wave3GProjectedProxy.residual_at_radius g G same]
    rfl
  have Xp : 0<⌊X⌋₊ := (by decide : 0<(13:ℕ)).trans_le priced.large
  refine ⟨proxyEq ▸ cap g Xp priced.strideBound,residEq ▸ Wave3GProjectedProxy.residual_unit g,?_⟩
  intro m good
  have typical' := typical G g same indices Ylo Yw rfl r1 X2 huge endpoints m good
  rw [proxyEq] at typical'
  exact typical'

end Wave3GBulkProxy

#print axioms Wave3GBulkProxy.actual
