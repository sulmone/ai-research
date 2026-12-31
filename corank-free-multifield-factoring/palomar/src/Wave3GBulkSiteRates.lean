/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GActualBulkSetup
public import Wave3GBulkCoupled
public import Wave3GBulkRates

@[expose] public section

noncomputable section
namespace Wave3GBulkSiteRates

open Real Finset Filter Coppersmith CoppersmithUnaryPeeling IntegerInputScales
open OriginalUniformSignedScales AuxiliaryPrintedScales FieldIncidences FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open Wave3GBulkCandidate Wave3GBulkCoupled
open Wave3GProjectedEndpoint (radiusCenter)
open scoped Classical Topology
set_option maxHeartbeats 2800000
set_option maxRecDepth 16500

/-- The actual peeling cutoff and rational geometry discharge every
per-site range, reference and spectral premise at a retained site. -/
theorem point (rh : RiemannHypothesis) {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q : ℕ} [Fact q.Prime],
    let W := (s.pHi+B)/2
    let a := B-eta_copp
    let e := bits kappa_u a N
    let A := alphabet kappa_u W N
    let V := alphabet kappa_u B N
    let M := height kappa_u N
    let y := alphabet kappa_u s.pLo N
    let ε := min (margin/48) (1/100)
    ∀{label : ZMod q} (f : Form (n+3)) (v w : Point) (vb : 0<v.2) (vp : v.1.Coprime v.2)
      (_ : v.2.Coprime q) (c : Fin (n+3)→ℤ) (_ : Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp),
    ActualFieldDegree.degree kappa_u N=n+3 → (v.1≤A ∧ v.2≤A) → |(v.1:ℝ)/v.2|≤1 →
    q≤alphabet kappa_u s.a1 N → PointData q y M V Q r label w →
    let X := radius (Q:=Q) (r:=r) f v w q N c
    let d := density (Q:=Q) (r:=r) f v w q N e c
    let rate := (1/kappa_u+kappa_u*B)/(3*a)
    let K := s.a1+W+B+50
    Priced (Q:=Q) (r:=r) f v w q N e c ∧ V^2≤N ∧
    exp (-((rate+ε)*H N))≤d ∧ d≤1 ∧ 64≤e ∧ (1/2:ℝ)*H N≤levelY e ∧ 2*levelY e≤workScale N ∧
    |log (⌊X⌋₊:ℕ)-radiusCenter kappa_u B N|≤K*H N ∧
    (∀x : ℕ,X/(2*(((2^e:ℕ):ℝ)^(256:ℝ)))≤x → (x:ℝ)≤X →
      0<x ∧ rootScale N≤10*FixedContentBand.index e x 1 ∧ FixedContentBand.index e x 1≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e x 1) := by
  let ε := min (margin/48) (1/100)
  let W := (s.pHi+B)/2
  let a := B-eta_copp
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have small : ε≤1/100 := min_le_right _ _
  obtain ⟨src,bulk⟩ := Wave3GPeelingRanges.peelingFits (ε:=1/10) close Bcap mp.le le_rfl incoming valid
  have κp := (show (0:ℝ)<1 by norm_num).trans bulk.kappaLow
  have Bp := (show (0:ℝ)<1/2 by norm_num).trans bulk.widthLow
  have Wp := (show (0:ℝ)<1/2 by norm_num).trans src.widthLow
  have ap := (show (0:ℝ)<1/2 by norm_num).trans bulk.cutoffLow
  have cp := (show (0:ℝ)<1/2 by norm_num).trans src.cutoffLow
  have room : 1/kappa_u+kappa_u*B<3*a := by
    apply (div_lt_one (show 0<3*a by positivity)).mp
    have x := bulk.rate
    change (1/kappa_u+kappa_u*B)/(3*a)+1/10<1 at x
    linarith only [x]
  have density : (1/kappa_u+kappa_u*B)/(3*a)+ε≤966/1000 := by
    have x := bulk.rate
    change (1/kappa_u+kappa_u*B)/(3*a)+1/10<1 at x
    linarith only [x,small]
  filter_upwards [Wave3GBulkRadius.geometry_at κp bulk.kappaHigh Wp Bp ap bulk.cutoffHigh cp bulk.spectral,
    Wave3GBulkRates.cut κp bulk.cutoffLow bulk.cutoffHigh,
    Wave3GBulkRates.radius rh (K:=s.a1+W+B+49) κp Bp ap ep bulk.lowerRoom room density]
    with N geometry cutoff reference
  intro n Q r q prime W' a' e A V M y ε' label f v w vb vp vu c site degree bounds strip qCap data X d rate K
  obtain ⟨Xp,cap,hN,VN,spectral⟩ := geometry f v w vb vp vu c site degree bounds strip qCap data
  obtain ⟨big,Ylo,Yhi,Yw⟩ := cutoff
  obtain ⟨Xbig,Lcap,lo,hi,dL,nearL,dU,endpoints⟩ := reference X Xp cap Yhi
  refine ⟨⟨hN,Xbig,nearL,lo,hi,spectral⟩,VN,dL,dU,big,Ylo,Yw,?_,endpoints⟩
  exact Lcap.trans_eq (by dsimp only [K,W'];ring)

end Wave3GBulkSiteRates

#print axioms Wave3GBulkSiteRates.point
