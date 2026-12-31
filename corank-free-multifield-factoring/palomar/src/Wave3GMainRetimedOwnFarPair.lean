/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedFarPair
public import Wave3GMainRetimedUnmarkedPair
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedOwnFarPair

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales PhysicalSignedPartition SignedPhysicalScore OriginalUniformCellGeometry
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GPrivateTenMainInputs (sigma degree width top)
open Wave3GMainRetimedFarPair (score)
open private degreeFits from Wave3GTerminalLaw
open FifthChildPointCase (value)
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology

set_option maxHeartbeats 4800000
set_option maxRecDepth 17000

/-- Far signed moments of two ordinary points read on one completed,
unconditioned retimed Main coefficient tape. -/
theorem far (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0 < ω) :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n V Q r : ℕ},
      n+2=degree N → V ≤ width N B (top N) →
      ∀ (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
        (P : MarkedPlane N B (q:=1) (Q:=Q) (r:=r) V f v w)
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
      |FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2) (fun z =>
        score N n e' h A m.ask (FifthOwnFieldCount.fieldValue n Q r f v z)*
        score N n e' h' A' m'.ask (FifthOwnFieldCount.fieldValue n Q r f w z))| ≤ 
      d*d'*(D N)^(-7*IntegerInputScales.B N) := by
  obtain ⟨C,C0,volume⟩ := Wave3GMainRetimedIdealPair.signed_volume rh grh ω ω0
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [volume,degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    OriginalMainVolumeBudget.normalize C C0,OriginalMainVolumeBudget.published,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),geometry]
    with N vol dim big norm combine precise geo
  intro B n V Q r deg widthBound f v w P form e e' m m'
    x y₀ A A' h h' k τ Y₀ p p' d d' yL yU hN h'N kN kLog ul ur la ra gap xc yc
    Ap A'p plog ax bx strict strict' good good'
  have fit : P.geom.width ≤ (width N B (top N):ℝ) := by
    rw [P.widthEq]
    exact Nat.cast_le.mpr widthBound
  obtain ⟨G,G',gx,gy,gr,gr',gj,gj',unit,estimate⟩ := vol (B:=B) P.geom n e e' P.root P.input form m m' deg fit P.sigmaEq
    yL yU hN h'N kN kLog ul ur la ra gap xc yc Ap A'p plog ax bx strict strict'
  have uniform (z : ℕ) :
      |score N n e' h A m.ask z|≤1 ∧ |score N n e' h' A' m'.ask z|≤1 := by
    simpa only [score,gx,gy,gr,gr',gj,gj'] using unit z
  let F := score N n e' h A m.ask
  let G₀ := score N n e' h' A' m'.ask
  let I := FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (target (n:=n) P.geom)
    (allowed P.geom n P.root) (tests P.geom n P.root P.input F G₀)
  let E := FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
    (fun z => F (FifthOwnFieldCount.fieldValue n Q r f v z)*
      G₀ (FifthOwnFieldCount.fieldValue n Q r f w z))
  have ideal : |I|≤
      74*(SignedPhysicalPlane.bound m.ask N ⌊A⌋₊ h C (power 2048) (32*257*L N)*
        SignedPhysicalPlane.bound m'.ask N ⌊A'⌋₊ h' C (power 2048) (32*257*L N))*
        (D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
    simpa only [I,F,G₀,score,gx,gy,gr,gr',gj,gj'] using estimate
  have weak := norm e' e' ⌊A⌋₊ ⌊A'⌋₊ h h' m.ask m'.ask I hN h'N good good' ideal
  have finite := Wave3GMainRetimedUnmarkedPair.finite big (deg.trans_le dim) f P F G₀
    (fun z=>(uniform z).1) (fun z=>(uniform z).2)
  have prec := precise 1 (by decide) (Nat.one_le_pow _ _ (by decide)) (exp (-H N)) (by simp)
  have d0 := (exp_pos _).le.trans good
  have d'0 := (exp_pos _).le.trans good'
  have cap := mul_le_mul good good' (exp_pos _).le d0
  have r0 : 0 ≤ (D N)^(-8*IntegerInputScales.B N) := rpow_nonneg (zero_le_one.trans geo.1) _
  have restore : 2*exp (-((N.size:ℝ)^10)) ≤ d*d'*(D N)^(-8*IntegerInputScales.B N) := by
    apply le_trans _ (prec.trans _)
    · simpa only [Nat.cast_one,mul_one] using
        mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 16) (exp_pos _).le
    · rw [pow_two]
      exact mul_le_mul_of_nonneg_right cap r0
  change |E-I| ≤ _ at finite
  change |I| ≤ _ at weak
  change |E| ≤ _
  calc
    |E| = |(E-I)+I| := by rw [sub_add_cancel]
    _ ≤ |E-I|+|I| := abs_add_le _ _
    _ ≤ d*d'*(D N)^(-8*IntegerInputScales.B N)+
        d*d'*(D N)^(-8*IntegerInputScales.B N+800001) := add_le_add (finite.trans restore) weak
    _ ≤ _ := by
      rw [←mul_add,add_comm ((D N)^(-8*IntegerInputScales.B N))]
      exact mul_le_mul_of_nonneg_left combine (mul_nonneg d0 d'0)

end Wave3GMainRetimedOwnFarPair

#print axioms Wave3GMainRetimedOwnFarPair.far
