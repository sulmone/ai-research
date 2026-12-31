/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkRadius
public import Wave3GBulkPrecision
public import Wave3GProjectedNearLaw
public import Wave3GProjectedAngleBudget
public import Wave3GProjectedTailPrice

@[expose] public section

noncomputable section
namespace Wave3GBulkCoupled

open Filter Real Finset FieldIncidences GaussianFibres GaussianMarginals GaussianSlice
open IntegerInputScales AuxiliaryPrintedScales CoefficientFibres OriginalUniformSignedScales
open Wave3GPhysicalAxes Wave3GProjectedGridIntegral Wave3GBulkCandidate
open EvaluationPlane KernelSmoothing PhysicalPointTest
open Wave3GAncestorLaw (evaluation)
open Wave3GTripleKernel (PrimitivePoint)
open FifthSourceIdealPair (multiplier)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Classical RealInnerProductSpace Topology
set_option maxHeartbeats 3700000
set_option maxRecDepth 18000

def start {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q : ℕ) (c : Fin (n+3)→ℤ) : ℤ :=
  intercept (Q:=Q) (r:=r) f w q c/(content (Q:=Q) (r:=r) f v w q c:ℤ)

def signedStep {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q : ℕ) (c : Fin (n+3)→ℤ) : ℤ :=
  stride Q r q v w/(content (Q:=Q) (r:=r) f v w q c:ℤ)

def halfWidth {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q N : ℕ) (c : Fin (n+3)→ℤ) : ℝ :=
  Wave3GScalarReference.width (n+1) Q r v w (divisor (Q:=Q) (r:=r) f v w q c) (noise N)

def center {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q : ℕ) (c : Fin (n+3)→ℤ) : ℝ :=
  Wave3GScalarReference.center (Q:=Q) (r:=r) f v w (divisor (Q:=Q) (r:=r) f v w q c) c

def radius {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q N : ℕ) (c : Fin (n+3)→ℤ) : ℝ :=
  8*(N.size:ℝ)^11*halfWidth (Q:=Q) (r:=r) f v w q N c

def density {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q N e : ℕ) (c : Fin (n+3)→ℤ) : ℝ :=
  FixedContentBand.dens e ⌊radius (Q:=Q) (r:=r) f v w q N c⌋₊ 1

def coordinate {n Q r q cut N : ℕ} {f : Form (n+3)} {v w : Point} {c : Fin (n+3)→ℤ}
    {vb : 0<v.2} {vp : v.1.Coprime v.2} (site : Site (Q:=Q) (r:=r) f v w q cut N c vb vp)
    (k : ℕ) (kp : 0<k) (phase : ℤ) :
    Coordinate k ((signedStep (Q:=Q) (r:=r) f v w q c).natAbs*k) :=
  ⟨fun j => start (Q:=Q) (r:=r) f v w q c+signedStep (Q:=Q) (r:=r) f v w q c*(phase*j.val),
    Nat.mul_pos site.stepPos kp,center (Q:=Q) (r:=r) f v w q c,
    halfWidth (Q:=Q) (r:=r) f v w q N c,site.widthPos⟩

theorem shifted_unit (h : ℕ) (a b : ℤ) (eq : b.natAbs=h) (u : h.Coprime a.natAbs) (s : ℤ) :
    h.Coprime (a+b*s).natAbs := by
  have cop := Int.isCoprime_iff_gcd_eq_one.mpr (show a.natAbs.gcd b.natAbs=1 from
    by rw [eq,Nat.gcd_comm];exact u)
  obtain ⟨x,y,same⟩ := cop
  have moved : IsCoprime (a+b*s) b := ⟨x,y-x*s,by linear_combination same⟩
  rw [Nat.coprime_comm,←eq]
  exact Int.isCoprime_iff_gcd_eq_one.mp moved

theorem raw_separate (v w : Point) (vb : 0<v.2) (_ : 0<w.2) (vp : v.1.Coprime v.2)
    (wp : w.1.Coprime w.2) (ne : v≠w) : PairGeometry.det v.1 v.2 w.1 w.2≠0 := by
  intro zero
  have eq : v.1*w.2=w.1*v.2 := by exact_mod_cast sub_eq_zero.mp zero
  have m : v.2∣w.2 := vp.symm.dvd_of_dvd_mul_left ⟨w.1,eq.trans (mul_comm _ _)⟩
  have m' : w.2∣v.2 := wp.symm.dvd_of_dvd_mul_left ⟨v.1,eq.symm.trans (mul_comm _ _)⟩
  have den := Nat.dvd_antisymm m m'
  rw [←den] at eq
  have num := Nat.eq_of_mul_eq_mul_right vb eq
  exact ne (Prod.ext num den)

theorem slope_separate (v w : Point) (vb : 0<v.2) (wb : 0<w.2)
    (ne : PairGeometry.det v.1 v.2 w.1 w.2≠0) : (v.1:ℝ)/v.2≠(w.1:ℝ)/w.2 := by
  intro h
  have b : (v.2:ℝ)≠0 := Nat.cast_ne_zero.mpr vb.ne'
  have c : (w.2:ℝ)≠0 := Nat.cast_ne_zero.mpr wb.ne'
  have eq := (div_eq_div_iff b c).mp h
  exact ne (sub_eq_zero.mpr (by exact_mod_cast eq))

theorem stripped_read {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q : ℕ) (c z : Fin (n+3)→ℤ) :
    value (Q:=Q) (r:=r) f v w q c z=evaluation (Q:=Q) (r:=r) f w z/(q:ℤ)/
      (content (Q:=Q) (r:=r) f v w q c:ℤ) := by
  unfold value divisor
  rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg q)]

structure Priced {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q N e : ℕ) (c : Fin (n+3)→ℤ) : Prop where
  strideBound : (signedStep (Q:=Q) (r:=r) f v w q c).natAbs≤N
  large : 13≤⌊radius (Q:=Q) (r:=r) f v w q N c⌋₊
  dLower : exp (-H N)≤density (Q:=Q) (r:=r) f v w q N e c
  indexLow : rootScale N≤10*FixedContentBand.index e ⌊radius (Q:=Q) (r:=r) f v w q N c⌋₊ 1
  indexHigh : FixedContentBand.index e ⌊radius (Q:=Q) (r:=r) f v w q N c⌋₊ 1≤3*rootScale N
  spectral : ∀(k : ℕ) (τ : ℝ),0<k → 0<τ → τ≤1 → log ((k:ℝ)/τ)≤4*H N →
      (workScale N+rootScale N*levelY e)/10≤15*log (radius (Q:=Q) (r:=r) f v w q N c)-
        33*log ((((signedStep (Q:=Q) (r:=r) f v w q c).natAbs*k:ℕ):ℝ)/τ) ∧
      (workScale N+rootScale N*levelY e)/10≤15*log (radius (Q:=Q) (r:=r) f v w q N c)-
        33*log (((signedStep (Q:=Q) (r:=r) f v w q c).natAbs*k:ℕ):ℝ)

end Wave3GBulkCoupled

#print axioms Wave3GBulkCoupled.shifted_unit
#print axioms Wave3GBulkCoupled.raw_separate
#print axioms Wave3GBulkCoupled.stripped_read
