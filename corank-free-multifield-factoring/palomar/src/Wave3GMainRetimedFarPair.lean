/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedIdealPair
public import Wave3GMainRetimedSignedPair

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedFarPair

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales PhysicalSignedPartition SignedPhysicalScore OriginalUniformCellGeometry
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GPrivateTenMainInputs (sigma degree width top)
open OriginalSignedRootTape
open FifthChildPointCase (value)
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology

set_option maxHeartbeats 4800000
set_option maxRecDepth 17000

/-- The signed score is defined on one axis alone. Its radial grid
does not change when the partner point changes. -/
def score {e : ℕ} (N n X h : ℕ) (outer : ℝ) (o : Request e) : ℕ→ℝ :=
  let r := exp (-(printedMeshCost N 100 ((n:ℝ)+2)))
  SinglePointResidual.read o h N
    (radialCount outer r (outer/(((2^X:ℕ):ℝ)^(256:ℝ)))) 2 outer r

/-- Far signed moments for the completed retimed Main coefficient
tape, with the exact guard and the same marked field law. The inputs
are the deterministic routed axis and progression bounds. -/
theorem far (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0 < ω) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n q y M V Q r : ℕ} [Fact q.Prime],
      n+2=degree N → 2 < q → q ≤ 2^topBits N → V ≤ width N B (top N) →
      ∀ (s : ZMod q),admissible q Q r s →
      ∀ (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ} (_pv : PointData q y M V Q r s v)
        (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w)
        (_form : PhysicalCommonContent.FieldForm P.geom n P.root P.input)
        {e e' : ℕ} (m m' : Mode e e' ω ω0),
      let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
      let y₀ := Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
      let A := 8*(N.size:ℝ)^11*x.width
      let A' := 8*(N.size:ℝ)^11*y₀.width
      let h := P.input.h.natAbs
      let h' := P.input.h'.natAbs
      let k := P.root.k.natAbs
      let τ := sinAngle P.geom n
      let Y₀ := levelY e'
      let p := PhysicalProgressionMargin.parent (test m.ask)
      let p' := PhysicalProgressionMargin.parent (test m'.ask)
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let d := ref m.ask ⌊A⌋₊ h
      let d' := ref m'.ask ⌊A'⌋₊ h'
      (24/25:ℝ)*H N ≤ Y₀ → Y₀ ≤ workScale N →
      h ≤ N → h' ≤ N → k ≤ N → log (k:ℝ) ≤ 10*Y₀ →
      h.Coprime P.input.x.natAbs → h'.Coprime P.input.y.natAbs →
      |(P.geom.a:ℝ)/P.geom.b| ≤ 11/12 → |(P.geom.A:ℝ)/P.geom.B| ≤ 11/12 →
      1/(ShortDescent.angleBins N:ℝ) ≤ |(P.geom.A:ℝ)/P.geom.B-(P.geom.a:ℝ)/P.geom.b| →
      |x.center| ≤ A/2 → |y₀.center| ≤ A'/2 → 1 ≤ A → 1 ≤ A' →
      (∀ p₀ : ℕ,0 < p₀ → p₀ ≤ 2^e → log (p₀:ℝ) ≤ 7*Y₀) →
      AxisBounds N e e' A → AxisBounds N e e' A' →
      (workScale N+rootScale N*Y₀)/20 ≤ 15*log A-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) →
      (workScale N+rootScale N*Y₀)/20 ≤ 15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-15*log (p':ℝ) →
      exp (-H N) ≤ d → exp (-H N) ≤ d' →
      |finiteMean N.size (sigma N B) R (fun z =>
        score N n e' h A m.ask (value q Q r f v z)*
        score N n e' h' A' m'.ask (value q Q r f w z))| ≤ 
      d*d'*(D N)^(-7*IntegerInputScales.B N) := by
  obtain ⟨C,C0,volume⟩ := Wave3GMainRetimedIdealPair.signed_volume rh grh ω ω0
  filter_upwards [volume,Wave3GMainRetimedSignedPair.signed C C0] with N vol finite
  intro B n q y M V Q r pr deg q2 qt widthBound s adm f v w pv P form e e' m m'
    x y₀ A A' h h' k τ Y₀ p p' R d d' yL yU hN h'N kN kLog ul ur la ra gap xc yc
    Ap A'p plog ax bx strict strict' good good'
  have fit : P.geom.width ≤ (width N B (top N):ℝ) := by
    rw [P.widthEq]
    exact Nat.cast_le.mpr widthBound
  obtain ⟨G,G',gx,gy,gr,gr',gj,gj',unit,estimate⟩ := vol (B:=B) P.geom n e e' P.root P.input form m m' deg fit P.sigmaEq
    yL yU hN h'N kN kLog ul ur la ra gap xc yc Ap A'p plog ax bx strict strict'
  have uniform (z : ℕ) :
      |score N n e' h A m.ask z|≤1 ∧ |score N n e' h' A' m'.ask z|≤1 := by
    simpa only [score,gx,gy,gr,gr',gj,gj'] using unit z
  have ideal :
      |FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (target (n:=n) P.geom)
        (allowed P.geom n P.root) (tests P.geom n P.root P.input
          (score N n e' h A m.ask) (score N n e' h' A' m'.ask))|≤
      74*(SignedPhysicalPlane.bound m.ask N ⌊A⌋₊ h C (power 2048) (32*257*L N)*
        SignedPhysicalPlane.bound m'.ask N ⌊A'⌋₊ h' C (power 2048) (32*257*L N))*
        (D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
    simpa only [score,gx,gy,gr,gr',gj,gj'] using estimate
  exact finite deg q2 qt s adm f pv P m.ask m'.ask ⌊A⌋₊ ⌊A'⌋₊
    (score N n e' h A m.ask) (score N n e' h' A' m'.ask)
    (fun z=>(uniform z).1) (fun z=>(uniform z).2) hN h'N good good' ideal

end Wave3GMainRetimedFarPair

#print axioms Wave3GMainRetimedFarPair.far
