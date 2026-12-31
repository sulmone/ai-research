/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPreparedBulkAxis
public import PhysicalPairOmission
import all PhysicalPairOmission

@[expose] public section

noncomputable section
namespace Wave3GProjectedGridIntegral

open Real Finset GaussianFibres GaussianSlice GaussianMarginals
open SignedCellTransport PhysicalSignedPartition PhysicalSignedCell
open PhysicalGaussianTails
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

/-- One physical coordinate of the projected Gaussian. The phase
changes the origin while preserving the actual center, width and step. -/
structure Coordinate (k m : ℕ) where
  origin : Fin k → ℤ
  stepPos : 0<m
  center : ℝ
  width : ℝ
  widthPos : 0<width

def Coordinate.axis {k m : ℕ} (a : Coordinate k m) (t : Fin k) : Axis :=
  ⟨a.width,m,a.origin t,a.center,a.widthPos,Nat.cast_pos.mpr a.stepPos⟩

def Coordinate.window {k m : ℕ} (a : Coordinate k m) (G : Grid m) (i : Slot G) : Window k :=
  ⟨a.origin,m,a.stepPos,(chart G i).start,(chart G i).len,(chart G i).wide,
    (chart G i).sign,(chart G i).unit,a.center,a.width,a.widthPos⟩

abbrev Tag (k : ℕ) := Fin k × (ℤ×ℤ)

/-- Integrate the signed cell bounds and pay the omitted tails on the
same projected countable Gaussian grid. The two axes may use unequal
content-stripped periods, as on the exact ancestor cofactor chart. -/
theorem integral {k m n : ℕ} (kp : 0<k) (x : Coordinate k m) (y : Coordinate k n)
    (G : Grid m) (H : Grid n) (ρ τ R L₁ L₂ ε : ℝ)
    (tp : 0<τ) (angle : ρ^2+τ^2=1) (R0 : 0≤R) (L0 : 0≤L₁) (L0' : 0≤L₂) (ε0 : 0≤ε)
    (ax : thetaError (1*x.width/m)≤1/2) (ay : thetaError (τ*y.width/n)≤1/2)
    (bx : thetaError (τ*x.width/m)≤1/2) (by₀ : thetaError (1*y.width/n)≤1/2)
    (lowerL : (PhysicalGeometricCells.node G.X G.r G.J:ℝ)≤L₁)
    (upperL : |x.center|+R*x.width≤G.X)
    (lowerR : (PhysicalGeometricCells.node H.X H.r H.J:ℝ)≤L₂)
    (upperR : |y.center|+R*y.width≤H.X)
    (f g : ℕ→ℝ) (fUnit : ∀j,|f j|≤1) (gUnit : ∀j,|g j|≤1) :
    let weight (p : Tag k) := joint (x.axis p.1) (y.axis p.1) ρ τ p.2
    let score (p : Tag k) :=
      f ((x.origin p.1+(m:ℤ)*p.2.1).natAbs)*g ((y.origin p.1+(n:ℤ)*p.2.2).natAbs)
    (∀(i : Slot G) (j : Slot H),
      let S := points kp (x.window G i) (y.window H j)
      |∑p∈S,weight p*score p|≤ε*∑p∈S,weight p) →
    |FibreWeights.mean weight score|≤
      ε+(64*tail R+8*((m:ℝ)+2*L₁)/x.width+8*((n:ℝ)+2*L₂)/y.width) := by
  intro weight score each
  let D := 64*tail R+8*((m:ℝ)+2*L₁)/x.width+8*((n:ℝ)+2*L₂)/y.width
  let bad : Set (Tag k) := {p | p.2 ∈ PhysicalGaussianTails.bad (x.axis p.1) (y.axis p.1) R L₁ L₂}
  have wp (p : Tag k) : 0<weight p := exp_pos _
  have rowSum (t : Fin k) : Summable (fun p : ℤ×ℤ => weight (t,p)) := by
    change Summable (fun p : ℤ×ℤ => joint (x.axis t) (y.axis t) ρ τ p)
    simp_rw [GaussianMarginals.factor _ _ tp (show thetaError (1*(x.axis t).width/(x.axis t).step)≤1/2 from ax)
      (show thetaError (τ*(y.axis t).width/(y.axis t).step)≤1/2 from ay)]
    exact GaussianPair.gridSummable _ _ _ _
  have rows (t : Fin k) : 0<∑' z : ℤ×ℤ,weight (t,z) :=
    FibreWeights.positive (rowSum t) (fun z => (wp (t,z)).le) (j:=(0,0)) (wp (t,(0,0)))
  have sw : Summable weight :=
    (summable_prod_of_nonneg (fun p => (wp p).le)).mpr ⟨rowSum, Summable.of_finite⟩
  let zero : Fin k := ⟨0,kp⟩
  have mass : 0<∑' p, weight p :=
    FibreWeights.positive sw (fun p => (wp p).le) (j:=(zero,(0,0))) (wp (zero,(0,0)))
  have omission : odds weight bad≤D := by
    apply PhysicalGaussianTails.mixture _ sw mass rows
    intro t
    exact onGrid (x.axis t) (y.axis t) tp angle R0 L0 L0' ax ay bx by₀
  let slots := (univ : Finset (Slot G × Slot H))
  let S (i : Slot G × Slot H) := points kp (x.window G i.1) (y.window H i.2)
  let left (p : Tag k) := x.origin p.1+(m:ℤ)*p.2.1
  let right (p : Tag k) := y.origin p.1+(n:ℤ)*p.2.2
  have mem (i : Slot G × Slot H) (p : Tag k) :
      p∈S i ↔ PhysicalCellCover.member (chart G i.1) (left p) ∧
        PhysicalCellCover.member (chart H i.2) (right p) := by
    dsimp only [S]
    rw [PhysicalCellCover.inBox]
    exact and_assoc.symm
  have geo := PhysicalSignedPartition.plane G H (x.axis zero) (y.axis zero) R L₁ L₂
    lowerL upperL lowerR upperR
  have dis : (slots : Set (Slot G × Slot H)).PairwiseDisjoint S := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro p pi pj
    obtain ⟨a,b⟩ := (mem i p).mp pi
    obtain ⟨c,d⟩ := (mem j p).mp pj
    exact geo.1 i j ne _ _ a b c d
  have covers (p : Tag k) (pm : p∉slots.biUnion S) : p∈bad := by
    by_contra outside
    simp only [bad,PhysicalGaussianTails.bad,PhysicalGaussianTails.left,PhysicalGaussianTails.right,
      PhysicalGaussianTails.small,PhysicalGaussianTails.outside,Set.mem_union,Set.mem_ofPred_eq,
      Coordinate.axis,GaussianSlice.pos,not_or,not_lt,not_le] at outside
    obtain ⟨i,hi,hj⟩ := geo.2 (left p) (right p)
      ⟨by simpa [left,Coordinate.axis] using outside.2.1,by simpa [left,Coordinate.axis] using outside.1.1⟩
      ⟨by simpa [right,Coordinate.axis] using outside.2.2,by simpa [right,Coordinate.axis] using outside.1.2⟩
    exact pm (mem_biUnion.mpr ⟨i,mem_univ _,(mem i p).mpr ⟨hi,hj⟩⟩)
  have bounded (p : Tag k) : |score p|≤1 := by
    dsimp only [score]
    rw [abs_mul]
    exact (mul_le_mul (fUnit _) (gUnit _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact GaussianCellAssembly.collect slots S dis weight score sw (fun p => (wp p).le) mass bounded ε0
    (fun i _ => each i.1 i.2)
    (PhysicalPairOmission.complement weight (fun p => (wp p).le) sw mass _ bad covers omission)

end Wave3GProjectedGridIntegral

#print axioms Wave3GProjectedGridIntegral.integral
