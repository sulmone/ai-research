/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairKernel

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPairCells

open Filter Real Finset IntegerInputScales
open OriginalUniformSignedScales (levelY printedMeshCost)
open OriginalUniformCellGeometry
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open PhysicalGeometricCells PhysicalSignedPartition PhysicalPointTest CoefficientCellLaw PositiveRetainedRectangle SignedCellTransport
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology

set_option maxHeartbeats 4000000
set_option maxRecDepth 14500

/-- Retimed two-site scalar slots with a common native determinant.
The grids are generated from the same spectral allowance as the Main
one-point proof, and share the actual phase labels of the pair. -/
theorem native_cells :
    ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root)
      (_form : PhysicalCommonContent.FieldForm g n root a) (e : ℕ)
      (o o' : Request e),
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j
    let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width
    let A' := 8*(N.size:ℝ)^11*y.width
    let P := PhysicalProgressionMargin.parent (test o)
    let P' := PhysicalProgressionMargin.parent (test o')
    let d : ℝ := n+2
    let k := root.k.natAbs
    let h := a.h.natAbs
    let h' := a.h'.natAbs
    let r := exp (-(printedMeshCost N 100 d))
    let b := A/((2^e:ℕ):ℝ)^(256:ℝ)
    let b' := A'/((2^e:ℕ):ℝ)^(256:ℝ)
    let debt := (workScale N+rootScale N*levelY e)/1280
    0 < N.size → d ≤ 2048*rootScale N → H N ≤ 2048*levelY e →
    0 < P → 0 < P' → h.Coprime a.x.natAbs → h'.Coprime a.y.natAbs →
    |x.center| ≤ A → |y.center| ≤ A' →
    (workScale N+rootScale N*levelY e)/20 ≤ 15*log A-33*log ((h*k:ℕ):ℝ)-15*log (P:ℝ) →
    (workScale N+rootScale N*levelY e)/20 ≤ 15*log A'-33*log ((h'*k:ℕ):ℝ)-15*log (P':ℝ) →
    ∃ G : Mesh (h*k) A r b,∃ G' : Mesh (h'*k) A' r b',
      ∃ K m : ℕ,0 < K ∧ k=K*m ∧
      ∀ i : Slot G.grid,∀ t : Slot G'.grid,
        let u := leftWindow g n root a (chart G.grid i)
        let v := rightWindow g n root a (chart G'.grid t)
        let kp := Int.natAbs_pos.mpr (kNonzero g n root)
        let R := 32*(N.size:ℝ)^11
        let δ := 16*(N.size:ℝ)^11*r
        ∃ c : Cell u h K e,∃ c' : Cell v h' K e,
          c.ask=o ∧ c'.ask=o' ∧ c.debt=debt ∧ c'.debt=debt ∧
          c.x=node G.grid.X G.grid.r (i.1.val+1) ∧ c'.x=node G'.grid.X G'.grid.r (t.1.val+1) ∧
          PhysicalArithmeticRectangle.spread u ≤ δ ∧ |PhysicalArithmeticRectangle.coordStart kp u|+δ ≤ R ∧
          PhysicalArithmeticRectangle.spread v ≤ δ ∧ |PhysicalArithmeticRectangle.coordStart kp v|+δ ≤ R := by
  filter_upwards [spectralGrid 2048 100 256 (1/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    with N mesh
  intro g n root a form e o o' j x y A A' P P' d k h h' r b b' debt jp ds yL pp pp' ul ur cx cy sx sy
  have kp : 0 < k := Int.natAbs_pos.mpr (kNonzero g n root)
  have hp : 0 < h := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' : 0 < h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have ap : 0 < A := mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _)) x.wp
  have ap' : 0 < A' := mul_pos (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr jp) _)) y.wp
  have d1 : 1 ≤ d := by dsimp only [d]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have sx' : (1/20:ℝ)*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e) ≤ 
      15*log A-33*log ((h*k:ℕ):ℝ)-15*log (P:ℝ) := by
    change (1/20:ℝ)*(workScale N+rootScale N*levelY e) ≤ _
    linarith only [sx]
  have sy' : (1/20:ℝ)*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e) ≤ 
      15*log A'-33*log ((h'*k:ℕ):ℝ)-15*log (P':ℝ) := by
    change (1/20:ℝ)*(workScale N+rootScale N*levelY e) ≤ _
    linarith only [sy]
  obtain ⟨rp,r1,⟨G⟩,trim⟩ := mesh e (h*k) P d A d1 ds (Nat.mul_pos hp kp) pp ap yL sx'
  obtain ⟨_,_,⟨G'⟩,trim'⟩ := mesh e (h'*k) P' d A' d1 ds (Nat.mul_pos hp' kp) pp' ap' yL sy'
  have smoothPos : (0:ℝ) < (2^e:ℕ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bp : 0 < b := div_pos ap (rpow_pos_of_pos smoothPos _)
  have bp' : 0 < b' := div_pos ap' (rpow_pos_of_pos smoothPos _)
  have debtEq :
      (1/20:ℝ)/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)=debt := by
    change (1/20:ℝ)/64*(workScale N+rootScale N*levelY e)=(workScale N+rootScale N*levelY e)/1280
    ring
  rw [debtEq] at trim trim'
  obtain ⟨K,m,Kp,split,cells⟩ := nativeCells g n root a form ul ur N e e o o'
    A A' r r b b' debt debt G G' bp bp' rp rp (r1.trans (by norm_num)) (r1.trans (by norm_num))
    trim trim' (fun _=>rfl) (fun _=>rfl) (fun _=>cx) (fun _=>cy)
  exact ⟨G,G',K,m,Kp,split,cells⟩

end Wave3GMainRetimedPairCells

#print axioms Wave3GMainRetimedPairCells.native_cells
