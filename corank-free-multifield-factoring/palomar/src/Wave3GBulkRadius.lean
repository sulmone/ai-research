/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkCandidate
public import Wave3GBulkAxisSpectral

@[expose] public section

noncomputable section
namespace Wave3GBulkRadius

open Real Finset Filter GaussianFibres FieldIncidences FifthIncoming FifthChildAlgebra
open EvaluationPlane KernelSmoothing OriginalUniformSignedScales IntegerInputScales
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open Wave3GProjectedEndpoint (radiusCenter)
open Wave3GPhysicalAxes Wave3GScalarReference Wave3GBulkCandidate
open Wave3GAncestorCofactor (determinant mark_divides_determinant)
open FifthSourceIdealPair (multiplier rationalHeight)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

def rawSite {q y M V Q r : ℕ} {s : ZMod q} {w : Point} (data : PointData q y M V Q r s w) :
    AuxiliaryOuterReferences.Site M V where
  h := (multiplier Q r w).natAbs
  b := w.2
  t := (w.1:ℝ)/w.2
  pos := by
    have eq := stepPositive data
    rw [FifthSourceUnit.step] at eq
    exact Int.natAbs_pos.mpr (neg_ne_zero.mp eq.ne')
  low := by
    have eq : (multiplier Q r w).natAbs=2*rationalHeight Q r w := by
      have h := congrArg Int.natAbs (stepHeight data)
      rw [FifthSourceUnit.step,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at h
      exact h
    rw [eq,Nat.cast_mul]
    have h : (M:ℝ)*V≤16*(rationalHeight Q r w:ℝ) := by exact_mod_cast data.heightLower
    linarith only [h]
  high := by
    have eq : (multiplier Q r w).natAbs=2*rationalHeight Q r w := by
      have h := congrArg Int.natAbs (stepHeight data)
      rw [FifthSourceUnit.step,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at h
      exact h
    rw [eq]
    have h := data.heightUpper
    omega
  left := by
    have h := (denominatorData data.denominator).2.1
    have z : V≤2*w.2 := by omega
    have z' : (V:ℝ)≤2*(w.2:ℝ) := by exact_mod_cast z
    linarith only [z']
  right := denominatorLe data.denominator
  t0 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  t1 := (div_le_one (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt data.below))).mpr (Nat.cast_le.mpr data.below.le)

theorem physical_eq {n N κq q y V Q r cut : ℕ} {κ : ℝ}
    {s : ZMod q} {f : Form (n+3)} {v w : Point} {c : Fin (n+3)→ℤ}
    (data : PointData q y (height κ N) V Q r s w) (d : ActualFieldDegree.degree κ N=n+3)
    (vb : 0<v.2) (vp : v.1.Coprime v.2) (qp : 0<q)
    (site : Site (Q:=Q) (r:=r) f v w q cut N c vb vp)
    (identity : κq=q) :
    let x := rawSite data
    let U := axis (n+1) v
    let W := axis (n+1) w
    let loss := (content (Q:=Q) (r:=r) f v w q c:ℝ)*‖W‖/‖remove U W‖
    8*(N.size:ℝ)^11*width (n+1) Q r v w (divisor (Q:=Q) (r:=r) f v w q c) (noise N)
      = outer κ N κq x.h x.b x.t/loss := by
  subst κq
  intro x U W loss
  have bp : 0<(w.2:ℝ) := Nat.cast_pos.mpr site.wb
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have gp : 0<(content (Q:=Q) (r:=r) f v w q c:ℝ) := Nat.cast_pos.mpr site.gpos
  have Mp : 0<‖remove U W‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    have z := site.widthPos
    unfold width at z
    rw [←h,mul_zero] at z
    exact (lt_irrefl _ z)
  have Wp : 0<‖W‖ := Mp.trans_le (remove_contracts U W)
  have pow : n+3-1=n+1+1 := by omega
  have row : EvaluationPlane.row (n+3) x.t=W := rfl
  unfold width outer
  rw [d,pow,row,stretch,abs_div,abs_mul,abs_of_pos (pow_pos bp _)]
  simp only [divisor,Int.cast_mul,Int.cast_natCast]
  rw [abs_of_pos (mul_pos qp' gp)]
  have sign : |(multiplier Q r w:ℝ)|=(x.h:ℝ) := by
    change |(multiplier Q r w:ℝ)|=((multiplier Q r w).natAbs:ℝ)
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  rw [sign,show x.b=w.2 from rfl]
  change 8*(N.size:ℝ)^11*((noise N:ℝ)*((x.h:ℝ)*(w.2:ℝ)^(n+1+1)/((q:ℝ)*
    (content (Q:=Q) (r:=r) f v w q c:ℝ))) *‖remove U W‖)=
    8*(N.size:ℝ)^11*(noise N:ℝ)*x.h*(w.2:ℝ)^(n+1+1)*‖W‖/(q:ℝ)/loss
  dsimp only [loss]
  field_simp [gp.ne',qp'.ne',Mp.ne',Wp.ne']

/-- Radius, period, and stride bounds on each literal stripped site. -/
theorem geometry_at {κ W B a cap : ℝ}
    (κp : 0<κ) (κ2 : κ<2) (Wp : 0<W) (Bp : 0<B)
    (ap : 0<a) (ahi : a≤1) (cap0 : 0<cap)
    (reserve : (1/2:ℝ)≤15*κ*B-18/κ) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q y cut : ℕ} [Fact q.Prime],
    let V := alphabet κ B N
    ∀{s : ZMod q} (f : Form (n+3)) (v w : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (c : Fin (n+3)→ℤ)
      (_ : Site (Q:=Q) (r:=r) f v w q cut N c vb vp),
    ActualFieldDegree.degree κ N=n+3 →
    (v.1≤alphabet κ W N ∧ v.2≤alphabet κ W N) →
    |(v.1:ℝ)/v.2|≤1 →
    q≤alphabet κ cap N → PointData q y (height κ N) V Q r s w →
    let h := (stride Q r q v w/(content (Q:=Q) (r:=r) f v w q c:ℤ)).natAbs
    let T := width (n+1) Q r v w (divisor (Q:=Q) (r:=r) f v w q c) (noise N)
    let X := 8*(N.size:ℝ)^11*T
    0<X ∧ |log X-radiusCenter κ B N|≤(cap+W+B+49)*H N ∧ h≤N ∧ V^2≤N ∧
    ∀(k : ℕ) (τ : ℝ),0<k → 0<τ → τ≤1 → log ((k:ℝ)/τ)≤4*H N →
      (workScale N+rootScale N*levelY (bits κ a N))/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ) ∧
      (workScale N+rootScale N*levelY (bits κ a N))/10≤15*log X-33*log ((h*k:ℕ):ℝ) := by
  filter_upwards [AuxiliaryPointDensity.cap κ cap κp cap0,
    Wave3GProjectedEndpoint.radius_envelope (W:=B) (Kq:=cap+1) (Kl:=W+B+3) κp κ2,
    Wave3GProjectedCenter.width_at_input (W+B+2),
    Wave3GBulkAxisSpectral.price (K:=W+B+3) κp Wp Bp ap ahi cap0 reserve,
    Wave3GBulkAxisSpectral.sizes κp Wp Bp,
    (alphabetScale κ W κp Wp).eventually (gt_mem_nhds (lt_add_one W)),
    (alphabetScale κ B κp Bp).eventually (gt_mem_nhds (lt_add_one B)),
    timeTop.eventually_gt_atTop 0] with N tags rad strip spectral sizes aw bw Hp
  intro n Q r q y cut prime V s f v w vb vp vu c site degree va vStrip qCap data h T X
  let x := rawSite data
  let A := alphabet κ W N
  let g := content (Q:=Q) (r:=r) f v w q c
  let loss := (g:ℝ)*‖axis (n+1) w‖/‖remove (axis (n+1) v) (axis (n+1) w)‖
  have qp := prime.out.pos
  have wb : w.1≤V ∧ w.2≤V := ⟨data.below.le.trans x.right,x.right⟩
  have qd := mark_divides_determinant v w vu site.wu site.same
  have gd : (g:ℤ)∣multiplier Q r w*(determinant v w/(q:ℤ)) := Int.gcd_dvd_right _ _
  have D := Wave3GBulkAxisSpectral.determinant_bound v w va wb
  have detp : 0<(determinant v w).natAbs := by
    have d0 := Int.natAbs_pos.mp site.stepPos
    contrapose! d0
    have dd : determinant v w=0 := Int.natAbs_eq_zero.mp (by omega)
    simp [stride,dd]
  have de := congrArg Int.natAbs (Int.ediv_mul_cancel qd)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at de
  have gD : g≤A*V := (Nat.le_of_dvd detp (by
    rw [←de]
    exact dvd_mul_of_dvd_left (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr site.contentDiv) _)).trans D
  have gp : 0<(g:ℝ) := Nat.cast_pos.mpr site.gpos
  have g1 : 1≤(g:ℝ) := Nat.one_le_cast.mpr site.gpos
  have a0 : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hg := log_le_log gp (show (g:ℝ)≤(A:ℝ)*V by exact_mod_cast gD)
  rw [log_mul a0.ne' v0.ne'] at hg
  have aL := (div_lt_iff₀ Hp).mp aw
  have bL := (div_lt_iff₀ Hp).mp bw
  have gl : log (g:ℝ)≤(W+B+2)*H N := by linarith only [hg,aL,bL]
  obtain ⟨Lp,Lcap'⟩ := strip n ((v.1:ℝ)/v.2) ((w.1:ℝ)/w.2) g vStrip site.strip g1 gl site.separation.le
  have Lcap : |log loss|≤(W+B+3)*H N := Lcap'.trans_eq (by ring)
  have eq : X=outer κ N q x.h x.b x.t/loss := physical_eq data degree vb vp qp site rfl
  obtain ⟨Xp,XL⟩ := rad q qp (tags q qp qCap) x loss Lp Lcap
  obtain ⟨hN,VN⟩ := sizes v w va wb (multiplier Q r w) x.high q g qp site.gpos qd gd
  refine ⟨eq.symm ▸ Xp,?_,hN,VN,?_⟩
  · rw [eq]
    exact XL.trans_eq (by ring)
  intro k τ kp τp τ1 period
  rw [eq]
  exact spectral q qp qCap v w x (multiplier Q r w) rfl va wb g k site.gpos kp qd gd
    site.stepPos τ loss τp τ1 Lp ((le_abs_self _).trans Lcap) period

end Wave3GBulkRadius

#print axioms Wave3GBulkRadius.physical_eq
#print axioms Wave3GBulkRadius.geometry_at
