/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorGrid
public import SignedPhysicalPlane
import all SignedPhysicalPlane

@[expose] public section

noncomputable section
namespace Wave3GAncestorWindows

open Real Finset CoefficientRectangles SignedCellTransport PhysicalSignedPartition
open PhysicalArithmeticRectangle PhysicalCommonContent
open scoped Classical
set_option maxHeartbeats 2600000

/-- The reflected window at a reduced ancestor cofactor axis. -/
def window {k h : ℕ} (kp : 0<k) (hp : 0<h) (stride intercept slope : ℤ)
    (G : Grid (h*k)) (i : Slot G) (width center : ℝ) (wp : 0<width) : Window k :=
  ⟨fun t => intercept+stride*(slope*(t.val:ℤ)), h*k, Nat.mul_pos hp kp,
    (chart G i).start,(chart G i).len,(chart G i).wide,(chart G i).sign,(chart G i).unit,
    center,width,wp⟩

theorem independentKey {k h K : ℕ} (kp : 0<k) (hp : 0<h) (Kp : 0<K)
    (kd : K∣k) (stride intercept slope : ℤ)
    (G : Grid (h*k)) (i : Slot G) (width center : ℝ) (wp : 0<width)
    (units : (stride*slope).natAbs.Coprime K) :
    let w := window kp hp stride intercept slope G i width center wp
    let a := (intercept:ZMod K).val
    let b := ((stride*slope:ℤ):ZMod K).val
    b.Coprime K ∧ ∀j∈range k,(w.residue (Window.tag kp j)).gcd K=SignedPhases.key a b K j := by
  intro w a b
  let positiveK : NeZero K := ⟨Kp.ne'⟩
  have hu : b.Coprime K := by
    change b.gcd K=1
    rw [show b.gcd K=(stride*slope).natAbs.gcd K from residueGcd K K Kp dvd_rfl _]
    exact units
  refine ⟨hu,?_⟩
  intro j hj
  let z := intercept+stride*(slope*(j:ℤ))
  have val : ((a+b*j:ℕ):ZMod K)=(z:ZMod K) := by
    rw [Nat.cast_add,Nat.cast_mul]
    dsimp only [a,b,z]
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    push_cast
    ring
  have mod : (a+b*j)≡(z:ZMod K).val [MOD K] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (val.trans (ZMod.natCast_zmod_val _).symm)
  have keyEq : SignedPhases.key a b K j=z.natAbs.gcd K :=
    mod.gcd_eq.trans (residueGcd K K Kp dvd_rfl z)
  have loc := signGcd w K (kd.trans (dvd_mul_left k h)) (Window.tag kp j)
  rw [keyEq,loc]
  have v : (Window.tag kp j).val=j := Nat.mod_eq_of_lt (mem_range.mp hj)
  simp only [w,window,v,z]

theorem unitResidues {k h : ℕ} (kp : 0<k) (hp : 0<h) (hEq : h=Int.natAbs stride)
    (intercept slope : ℤ) (G : Grid (h*k)) (i : Slot G)
    (width center : ℝ) (wp : 0<width) (unit : intercept.natAbs.Coprime h) :
    ∀t, h.Coprime ((window kp hp stride intercept slope G i width center wp).residue t) := by
  intro t
  let w := window kp hp stride intercept slope G i width center wp
  have g := signGcd w h (dvd_mul_right h k) t
  have startUnit : (intercept+stride*(slope*(t.val:ℤ))).natAbs.Coprime h := by
    rw [hEq] at unit ⊢
    have u : IsCoprime intercept stride := Int.isCoprime_iff_gcd_eq_one.mpr unit
    obtain ⟨a,b,eq⟩ := u
    apply Int.isCoprime_iff_gcd_eq_one.mp
    refine ⟨a,b-a*(slope*(t.val:ℤ)),?_⟩
    linear_combination eq
  exact Nat.Coprime.symm (by rw [Nat.Coprime,g];exact startUnit)

/-- The smoothness cell for a retained reflected interval. Its
arithmetic period is the actual stripped stride times the tag count.
The leading spectral reserve already pays the radial trim. -/
theorem arithmeticCell {k h e : ℕ} (kp : 0<k) (hp : 0<h)
    (stride intercept slope : ℤ) (hEq : h=Int.natAbs stride)
    (G : Grid (h*k)) (i : Slot G) (width center debt trim : ℝ) (wp : 0<width)
    (unit : intercept.natAbs.Coprime h)
    (positive : 0<PhysicalGeometricCells.node G.X G.r (i.1.val+1))
    (endpt : ((PhysicalGeometricCells.node G.X G.r (i.1.val+1)+(chart G i).len:ℕ):ℝ)≤G.X)
    (lenPrice : log G.X-trim≤log ((chart G i).len:ℝ))
    (strict : 33*log ((h*k:ℕ):ℝ)-15*log G.X+32*trim≤ -32*debt) :
    let w := window kp hp stride intercept slope G i width center wp
    ∃K : ℕ, 0<K ∧ K∣k ∧ ∃c : PositiveRetainedRectangle.Cell w h K e,
      c.ask=.ordinary ∧ c.debt=debt ∧ c.x=PhysicalGeometricCells.node G.X G.r (i.1.val+1) := by
  intro w
  obtain ⟨K,b,split,cop,supported⟩ := PhysicalPhases.split h k kp
  have d : K∣k := ⟨b,split⟩
  have Kp : 0<K := Nat.pos_of_ne_zero (fun h=>kp.ne' (by simpa [h] using split))
  let c : PositiveRetainedRectangle.Cell w h K e :=
    ⟨PhysicalGeometricCells.node G.X G.r (i.1.val+1),rfl,positive,rfl,b,split,cop,supported,
      unitResidues kp hp hEq _ _ G i _ _ wp unit,.ordinary,G.X,1,trim,debt,endpt,le_rfl,
      by simpa only [w,window,log_one,sub_zero] using lenPrice,by
        simpa only [w,window,PhysicalPointTest.test,PhysicalProgressionMargin.parent,mul_one,
          Nat.cast_one,log_one,mul_zero,add_zero] using strict⟩
  exact ⟨K,Kp,d,c,rfl,rfl,rfl⟩

end Wave3GAncestorWindows

#print axioms Wave3GAncestorWindows.independentKey
#print axioms Wave3GAncestorWindows.unitResidues
#print axioms Wave3GAncestorWindows.arithmeticCell
