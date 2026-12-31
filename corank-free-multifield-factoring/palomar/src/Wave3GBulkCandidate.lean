/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkRetained
public import Wave3GPhysicalBulkSite
public import Wave3GPhysicalProgression
public import Wave3GExactBulkScore
public import Wave3GPhysicalSingleLaw

@[expose] public section

noncomputable section
namespace Wave3GBulkCandidate

open Real Finset Filter CoefficientFibres FieldIncidences FifthIncoming FifthChildAlgebra
open Wave3GPhysicalAxes Wave3GScalarReference Wave3GAncestorPlaneLaw
open Wave3GAncestorCofactor (determinant mark_divides_determinant)
open Wave3GAncestorLaw (evaluation)
open FifthSourceIdealPair (multiplier)
open AuxiliaryPrintedScales
open scoped Classical Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def intercept {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (w : Point) (q : ℕ) (c : Fin (n+2)→ℤ) : ℤ :=
  evaluation (Q:=Q) (r:=r) f w c/q

def stride (Q r q : ℕ) (v w : Point) : ℤ := multiplier Q r w*(determinant v w/(q:ℤ))

def content {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : Point) (q : ℕ) (c : Fin (n+2)→ℤ) : ℕ :=
  Int.gcd (intercept (Q:=Q) (r:=r) f w q c) (stride Q r q v w)

def divisor {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : Point) (q : ℕ) (c : Fin (n+2)→ℤ) : ℤ :=
  (q:ℤ)*(content (Q:=Q) (r:=r) f v w q c:ℤ)

def value {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : Point) (q : ℕ)
    (c z : Fin (n+2)→ℤ) : ℤ := evaluation (Q:=Q) (r:=r) f w z / divisor (Q:=Q) (r:=r) f v w q c

/-- The retained site uses the exact divided and content-stripped
cofactor on the original ancestor fibre. -/
structure Site {n Q r : ℕ} (f : FieldIncidences.Form (n+3)) (v w : Point)
    (q cut N : ℕ) (c : Fin (n+3)→ℤ) (vb : 0<v.2) (vp : v.1.Coprime v.2) where
  wb : 0<w.2
  wp : w.1.Coprime w.2
  wu : w.2.Coprime q
  same : FieldIncidences.slope q w=FieldIncidences.slope q v
  wstep : multiplier Q r w≠0
  separation : 1/(N.size:ℝ)^4 < |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|
  strip : |(w.1:ℝ)/w.2|≤11/12
  smooth : SmoothIntervals.smooth cut (content (Q:=Q) (r:=r) f v w q c)
  gpos : 0<content (Q:=Q) (r:=r) f v w q c
  contentDiv : ((content (Q:=Q) (r:=r) f v w q c):ℤ)∣determinant v w/(q:ℤ)
  stepPos : 0<(stride Q r q v w/(content (Q:=Q) (r:=r) f v w q c:ℤ)).natAbs
  startUnit : (stride Q r q v w/(content (Q:=Q) (r:=r) f v w q c:ℤ)).natAbs.Coprime
    (intercept (Q:=Q) (r:=r) f w q c/(content (Q:=Q) (r:=r) f v w q c:ℤ)).natAbs
  D0 : divisor (Q:=Q) (r:=r) f v w q c≠0
  divides : ∀z : Fibre (primitive v vb vp) c,
    divisor (Q:=Q) (r:=r) f v w q c∣evaluation (Q:=Q) (r:=r) f w z.val
  range : Set.range (fun i : Image (primitive v vb vp) (primitive w wb wp) (primitive w wb wp) c =>
      Wave3GScalarProgression.cofactor (Q:=Q) (r:=r) f w (divisor (Q:=Q) (r:=r) f v w q c) i.val.1)=
    Set.range (fun i : ℤ => (GaussianContent.value
      (intercept (Q:=Q) (r:=r) f w q c/(content (Q:=Q) (r:=r) f v w q c:ℤ))
      (stride Q r q v w/(content (Q:=Q) (r:=r) f v w q c:ℤ)).natAbs i:ℚ))
  widthPos : 0<width (n+1) Q r v w (divisor (Q:=Q) (r:=r) f v w q c) (noise N)
  centerCap : |Wave3GScalarReference.center (Q:=Q) (r:=r) f v w (divisor (Q:=Q) (r:=r) f v w q c) c|≤
    (8*(N.size:ℝ)^11*width (n+1) Q r v w (divisor (Q:=Q) (r:=r) f v w q c) (noise N))/2

theorem point_unit {q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q} {w : Point}
    (site : PointData q y M V Q r s w) : w.2.Coprime q := by
  apply Nat.Coprime.symm ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr ?_)
  intro d
  have z : (w.2:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr d
  have e : (w.1:ZMod q)=0 := by simpa only [z,mul_zero] using site.slope
  have v := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e) d
  have prim : w.1.gcd w.2=1 := site.primitive
  exact (Fact.out : q.Prime).not_dvd_one (prim ▸ v)

theorem point_slope {q y M V Q r : ℕ} [Fact q.Prime] {s : ZMod q} {w : Point}
    (site : PointData q y M V Q r s w) : FieldIncidences.slope q w=s.val := by
  have z : (w.2:ZMod q)≠0 := fun h =>
    (Fact.out : q.Prime).coprime_iff_not_dvd.mp (point_unit site).symm ((ZMod.natCast_eq_zero_iff _ _).mp h)
  unfold FieldIncidences.slope
  rw [site.slope,mul_assoc,mul_inv_cancel₀ z,mul_one]

/-- Construct every literal bulk site in the kept rational set, with
its exact projected progression and the correct smooth content. -/
theorem sites {n q y M V Q r cut N : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3))
    (v : Point) (vb : 0<v.2) (vp : v.1.Coprime v.2) (vu : v.2.Coprime q)
    (vstep : multiplier Q r v≠0) (vstrip : |(v.1:ℝ)/v.2|≤1)
    (label : ZMod q) (vl : FieldIncidences.slope q v=label.val)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (c : Fin (n+3)→ℤ)
    (ancestor : q∣(evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (large : 2≤N.size) (central : ‖coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2)
    (upper : Finset ℕ)
    (primes : ∀p : ℕ,p.Prime → cut<p → p∣(evaluation (Q:=Q) (r:=r) f v c).natAbs → p∈upper)
    (base : ∀w∈childBox q y M V Q r label,IsCoprime (FieldIncidences.evaluation f w) (multiplier Q r w))
    (height : ∀w∈childBox q y M V Q r label,
      |(FieldIncidences.evaluation f w:ℝ)|≤(noise N:ℝ)*|stretch (n+1) Q r w|) :
    ∀w∈Wave3GBulkRetained.retained (childBox q y M V Q r label) v upper q (1/(N.size:ℝ)^4),
      Nonempty (Site (Q:=Q) (r:=r) f v w q cut N c vb vp) := by
  intro w keep
  obtain ⟨ws,no,sep⟩ := Wave3GBulkRetained.retained_support _ v upper q _ w keep
  have data := pointData label hQ hr ws
  have wb : 0<w.2 := (Nat.zero_le _).trans_lt data.below
  have wu := point_unit data
  have same := (point_slope data).trans vl.symm
  have step : multiplier Q r w≠0 := by
    have h := stepPositive data
    rw [FifthSourceUnit.step] at h
    exact neg_ne_zero.mp h.ne'
  have strip : |(w.1:ℝ)/w.2|≤11/12 := by
    have wp : 0<(w.2:ℝ) := Nat.cast_pos.mpr wb
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) wp.le)]
    apply (div_le_iff₀ wp).mpr
    have p : (12:ℝ)*w.1≤11*(w.2:ℝ) := by exact_mod_cast data.strip
    linarith only [p]
  have Jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr (by omega)
  have det0 : determinant v w≠0 := by
    intro zero
    have eq : (w.1:ℝ)*v.2=(v.1:ℝ)*w.2 := by exact_mod_cast
      ((mul_comm (w.1:ℤ) (v.2:ℤ)).trans (sub_eq_zero.mp zero))
    have rel := (div_eq_div_iff (Nat.cast_ne_zero.mpr wb.ne') (Nat.cast_ne_zero.mpr vb.ne')).mpr eq
    rw [rel,sub_self,abs_zero] at sep
    exact (not_lt_of_ge (one_div_nonneg.mpr (pow_nonneg Jp.le _))) sep
  have qd := mark_divides_determinant v w vu wu same
  have dq0 : determinant v w/(q:ℤ)≠0 := by
    intro z
    have eq := Int.ediv_mul_cancel qd
    rw [z,zero_mul] at eq
    exact det0 eq.symm
  have d0 : stride Q r q v w≠0 := mul_ne_zero step dq0
  have ⟨gP,smooth,gdiv,stepNZ,unit,Tp,Ccap⟩ := Wave3GPhysicalBulkSite.actual f v w vb wb vp data.primitive
    vu wu same c ancestor (base w ws) step
    (fun p hp big root pd => no p (primes p hp big root) (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr pd)))
    N.size (noise N) (Nat.cast_le.mpr large) (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
    central (height w ws) vstrip strip sep.le
  have ⟨D0,h0,divides,range⟩ := Wave3GPhysicalProgression.stripped_image f v w vb wb vp data.primitive
    vstep vu wu same c ancestor d0
  refine ⟨⟨wb,data.primitive,wu,same,step,sep,strip,smooth,gP,gdiv,h0,unit,D0,divides,range,?_,?_⟩⟩
  · simpa only [width,divisor,content,intercept,stride,Int.cast_mul,Int.cast_natCast] using Tp
  · simpa only [Wave3GScalarReference.center,width,divisor,content,intercept,stride,Int.cast_mul,Int.cast_natCast] using Ccap

theorem score_hit {n q Q r cut N : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3)) (v w : Point)
    (c : Fin (n+3)→ℤ) (vb : 0<v.2) (vp : v.1.Coprime v.2)
    (site : Site (Q:=Q) (r:=r) f v w q (2^cut) N c vb vp)
    (z : Fibre (primitive v vb vp) c) :
    ScalarPopulations.hit (2^cut) q (evaluation (Q:=Q) (r:=r) f w z.val).natAbs ↔
      0<(PhysicalPointTest.test (.ordinary (e:=cut))).read
        (value (Q:=Q) (r:=r) f v w q c z.val).natAbs := by
  let g := content (Q:=Q) (r:=r) f v w q c
  let a := evaluation (Q:=Q) (r:=r) f w z.val
  obtain ⟨i,hi⟩ := site.divides z
  change a=((q:ℤ)*(g:ℤ))*i at hi
  have qP := (Fact.out : q.Prime).pos
  have q0 : (q:ℤ)≠0 := Nat.cast_ne_zero.mpr qP.ne'
  have g0 : (g:ℤ)≠0 := Nat.cast_ne_zero.mpr site.gpos.ne'
  have qdvd : (q:ℤ)∣a := ⟨(g:ℤ)*i,by rw [hi];ring⟩
  have aq : a/(q:ℤ)=(g:ℤ)*i := by
    rw [hi,mul_assoc,Int.mul_ediv_cancel_left _ q0]
  have ga : (g:ℤ)∣a/(q:ℤ) := ⟨i,aq⟩
  have eq : a/(q:ℤ)/(g:ℤ)=value (Q:=Q) (r:=r) f v w q c z.val := by
    rw [aq,Int.mul_ediv_cancel_left _ g0]
    change i=a/((q:ℤ)*(g:ℤ))
    rw [hi,Int.mul_ediv_cancel_left _ (mul_ne_zero q0 g0)]
  exact (Wave3GExactBulkScore.hit qP a qdvd ga site.smooth).trans (by rw [eq])

end Wave3GBulkCandidate

#print axioms Wave3GBulkCandidate.sites
#print axioms Wave3GBulkCandidate.score_hit
