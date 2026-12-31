/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConditionedPrice
public import Wave3GAncestorCofactor
public import Wave3GProjectedEndpoint
public import AuxiliaryFieldGeometry
import all AuxiliaryFieldGeometry

@[expose] public section

noncomputable section
namespace Wave3GBulkAxisSpectral

open Real Filter IntegerInputScales AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales (levelY)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open Wave3GAncestorCofactor
open scoped Topology
set_option maxHeartbeats 2100000

/-- The exact multiplied, divided and stripped stride costs at most
the ancestor determinant in addition to the original site multiplier. -/
theorem step {q g : ℕ} (qp : 0<q) (gp : 0<g) (d h : ℤ)
    (marked : (q:ℤ)∣d) (content : (g:ℤ)∣h*(d/(q:ℤ))) :
    ((h*(d/(q:ℤ))/(g:ℤ)).natAbs:ℝ)≤(h.natAbs:ℝ)*d.natAbs := by
  have a := congrArg Int.natAbs (Int.ediv_mul_cancel marked)
  have b := congrArg Int.natAbs (Int.ediv_mul_cancel content)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at a
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul] at b
  have c : (d/(q:ℤ)).natAbs≤d.natAbs :=
    a ▸ Nat.le_mul_of_pos_right _ qp
  exact_mod_cast (b ▸ (Nat.le_mul_of_pos_right _ gp) |>.trans (Nat.mul_le_mul_left _ c))

theorem determinant_bound (v w : ℕ×ℕ) {A V : ℕ}
    (va : v.1≤A ∧ v.2≤A) (wb : w.1≤V ∧ w.2≤V) :
    (determinant v w).natAbs≤A*V := by
  have a : (v.2:ℤ)*w.1≤((A*V:ℕ):ℤ) := by exact_mod_cast Nat.mul_le_mul va.2 wb.1
  have b : (v.1:ℤ)*w.2≤((A*V:ℕ):ℤ) := by exact_mod_cast Nat.mul_le_mul va.1 wb.2
  have z : 0≤(v.2:ℤ)*w.1 := by positivity
  have u : 0≤(v.1:ℤ)*w.2 := by positivity
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,determinant]
  exact abs_le.mpr ⟨by linarith only [z,b],by linarith only [a,u]⟩

/-- The leading spectral margin pays the actual modified width and
the full projected all-angle period. The same estimate applies to
the far signed rectangle by dropping the reciprocal sine. -/
theorem price {κ W B a cap K : ℝ}
    (κp : 0<κ) (Wp : 0<W) (Bp : 0<B) (ap : 0<a) (ahi : a≤1) (cap0 : 0<cap)
    (reserve : (1/2:ℝ)≤15*κ*B-18/κ) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,0<q → q≤alphabet κ cap N →
    ∀ v w : ℕ×ℕ,
    ∀ x : AuxiliaryOuterReferences.Site (height κ N) (alphabet κ B N),
    ∀ h : ℤ,x.h=h.natAbs →
      (v.1≤alphabet κ W N ∧ v.2≤alphabet κ W N) →
      (w.1≤alphabet κ B N ∧ w.2≤alphabet κ B N) →
      ∀g k : ℕ,0<g → 0<k → (q:ℤ)∣determinant v w →
      (g:ℤ)∣h*(determinant v w/(q:ℤ)) →
      let h' := (h*(determinant v w/(q:ℤ))/(g:ℤ)).natAbs
      0<h' → ∀τ loss : ℝ,0<τ → τ≤1 → 0<loss → log loss≤K*H N →
      log ((k:ℝ)/τ)≤4*H N →
      let X := outer κ N q x.h x.b x.t/loss
      (workScale N+rootScale N*levelY (bits κ a N))/10≤
        15*log X-33*log (((h'*k:ℕ):ℝ)/τ) ∧
      (workScale N+rootScale N*levelY (bits κ a N))/10≤
        15*log X-33*log ((h'*k:ℕ):ℝ) := by
  let C := max K (W+B+6)
  have aLim := (alphabetScale κ W κp Wp).eventually (gt_mem_nhds (lt_add_one W))
  have bLim := (alphabetScale κ B κp Bp).eventually (gt_mem_nhds (lt_add_one B))
  filter_upwards [Wave3GConditionedPrice.spectralAfterConditioning κp Bp ap ahi cap0 reserve
      (debtRate:=C),aLim,bLim,timeTop.eventually_gt_atTop 0] with N pay aw bw Hp
  intro q qp qCap v w x h hh vv ww g k gp kp qd gd h' Hp' τ loss τp τ1 Lp Lpay kpay X
  let V := alphabet κ B N
  let A := alphabet κ W N
  let stride := (((h'*k:ℕ):ℝ)/τ)/(x.h:ℝ)
  have strideP : 0<stride := div_pos (div_pos (Nat.cast_pos.mpr (Nat.mul_pos Hp' kp)) τp)
    (Nat.cast_pos.mpr x.pos)
  have AP : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have VP : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have kP : 0<(k:ℝ)/τ := div_pos (Nat.cast_pos.mpr kp) τp
  have sa : (h':ℝ)≤(x.h:ℝ)*((A:ℝ)*V) := by
    have b := step qp gp (determinant v w) h qd gd
    change (h':ℝ)≤(h.natAbs:ℝ)*(determinant v w).natAbs at b
    rw [←hh] at b
    exact b.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast determinant_bound v w vv ww) (Nat.cast_nonneg _))
  have up : stride≤((A:ℝ)*V)*((k:ℝ)/τ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr x.pos)).mpr
    rw [Nat.cast_mul,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_right sa kP.le).trans_eq (by ring)
  have sp := log_le_log strideP up
  rw [log_mul (mul_pos AP VP).ne' kP.ne',log_mul AP.ne' VP.ne'] at sp
  have wCap := (div_lt_iff₀ Hp).mp aw
  have bCap := (div_lt_iff₀ Hp).mp bw
  change log (A:ℝ)<(W+1)*H N at wCap
  change log (V:ℝ)<(B+1)*H N at bCap
  have debt : log stride≤C*H N := by
    have cl := mul_le_mul_of_nonneg_right (le_max_right K (W+B+6)) Hp.le
    linarith only [sp,wCap,bCap,kpay,cl]
  have strict := pay q qp qCap x loss stride Lp strideP
    (Lpay.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Hp.le)) debt
  have eq : (x.h:ℝ)*stride=((h'*k:ℕ):ℝ)/τ := by
    dsimp only [stride]
    field_simp [(Nat.cast_pos.mpr x.pos : (0:ℝ)<x.h).ne']
  rw [eq] at strict
  refine ⟨strict,?_⟩
  have p : 0<((h'*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos Hp' kp)
  have τgrow : ((h'*k:ℕ):ℝ)≤((h'*k:ℕ):ℝ)/τ :=
    (le_div_iff₀ τp).mpr (mul_le_of_le_one_right p.le τ1)
  have more := log_le_log p τgrow
  linarith only [strict,more]

/-- The actual stripped strides and pair determinants fit the printed
integer bit bounds even after conditioning on the exact ancestor. -/
theorem sizes {κ W B : ℝ} (κp : 0<κ) (Wp : 0<W) (Bp : 0<B) :
    ∀ᶠ N : ℕ in atTop,
    let M := height κ N
    let A := alphabet κ W N
    let V := alphabet κ B N
    ∀ v w : ℕ×ℕ, (v.1≤A ∧ v.2≤A) → (w.1≤V ∧ w.2≤V) →
    ∀ h : ℤ,h.natAbs≤M*V → ∀q g : ℕ,0<q → 0<g →
      (q:ℤ)∣determinant v w → (g:ℤ)∣h*(determinant v w/(q:ℤ)) →
    (h*(determinant v w/(q:ℤ))/(g:ℤ)).natAbs≤N ∧ V^2≤N := by
  filter_upwards [AuxiliaryFieldGeometry.alphabetPower κ κ W (1/4) κp κp Wp (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower κ κ B (1/4) κp κp Bp (by norm_num),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with
    N a b Mpos Np
  intro M A V v w av bw h hh q g qp gp marked content
  have M1 : (1:ℝ)≤M := Nat.one_le_cast.mpr Mpos
  have Mp := zero_lt_one.trans_le M1
  have Vr : 0≤(V:ℝ) := Nat.cast_nonneg _
  have Mp2 : M^2≤N := by
    let d := ActualFieldDegree.degree κ N
    have d2 : (2:ℝ)≤d := Nat.cast_le.mpr ((by decide : 2≤3).trans (ActualFieldDegree.rounding _).2.1)
    have pos : 0<(N:ℝ) := Nat.cast_pos.mpr Np
    have h : (M:ℝ)≤(N:ℝ)^(1/(d:ℝ)) := Nat.floor_le (rpow_nonneg pos.le _)
    have l := pow_le_pow_left₀ (Nat.cast_nonneg M) h 2
    have t : ((N:ℝ)^(1/(d:ℝ)))^2≤N := by
      rw [←rpow_natCast,←rpow_mul pos.le]
      have q : (1/(d:ℝ))*(2:ℕ)≤1 := by
        rw [div_mul_eq_mul_div,one_mul,Nat.cast_ofNat]
        exact (div_le_one (by linarith only [d2])).mpr d2
      exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr Np) q).trans_eq (rpow_one _)
    exact_mod_cast l.trans t
  have v2 : (V:ℝ)^2≤(M:ℝ)^(1/2:ℝ) := by
    have bb : (V:ℝ)≤(M:ℝ)^(1/4:ℝ) := b
    have q := pow_le_pow_left₀ Vr bb 2
    apply q.trans_eq
    rw [←rpow_natCast,←rpow_mul Mp.le]
    congr 1
    norm_num
  have AV : (A:ℝ)*(V:ℝ)^2≤M := by
    apply (mul_le_mul a v2 (sq_nonneg _) (rpow_nonneg Mp.le _)).trans
    rw [←rpow_add Mp]
    exact (rpow_le_rpow_of_exponent_le M1 (by norm_num : (1/4:ℝ)+1/2≤1)).trans_eq (rpow_one _)
  have nV : V^2≤N := by
    have x : V^2≤M := by
      have bound := (rpow_le_rpow_of_exponent_le M1 (by norm_num : (1/2:ℝ)≤1)).trans_eq (rpow_one _)
      exact_mod_cast v2.trans bound
    exact x.trans ((Nat.le_mul_of_pos_right M Mpos).trans (by simpa only [pow_two] using Mp2))
  have hB := step qp gp (determinant v w) h marked content
  have dB : ((determinant v w).natAbs:ℝ)≤(A:ℝ)*V := by exact_mod_cast determinant_bound v w av bw
  have q : ((h*(determinant v w/(q:ℤ))/(g:ℤ)).natAbs:ℝ)≤(M:ℝ)^2 := by
    calc
      _ ≤ (h.natAbs:ℝ)*(determinant v w).natAbs := hB
      _ ≤ ((M:ℝ)*V)*((A:ℝ)*V) := mul_le_mul (by exact_mod_cast hh) dB (Nat.cast_nonneg _)
        (mul_nonneg Mp.le Vr)
      _ = (M:ℝ)*((A:ℝ)*(V:ℝ)^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left AV Mp.le).trans_eq (by ring)
  exact ⟨(Nat.cast_le.mp (by exact_mod_cast q)).trans Mp2,nV⟩

end Wave3GBulkAxisSpectral

#print axioms Wave3GBulkAxisSpectral.price

#print axioms Wave3GBulkAxisSpectral.sizes
