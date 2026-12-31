/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FifthSharpDensity
public import MainInternalRational
public import BitYBackendRate
import all FifthSharpDensity
import all MainInternalRational
import all BitYBackendRate

@[expose] public section

/-! The marked rational carrier keeps the narrow raw-rank loss after
removing the entered prime from its numerator and denominator sets. -/
noncomputable section
namespace MainMarkedRationalPriceCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open FifthIncoming (childNumerators childDenominatorsAt childReference numeratorEnd)
open AuxiliaryTaggedPopulation (topLower)
open BitYBackend (Rate)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 5800000

theorem relative (rh : RiemannHypothesis) :
    ∃ minV : ℕ, ∀ᶠ N : ℕ in atTop, ∀ M V q : ℕ, minV≤V → 0<M → q.Prime → (94/100:ℝ)*H N≤log (q:ℝ) →
      log (V:ℝ)≤N.size →
      let e := rationalBits N
      let y := rationalCutoff N
      let X := numeratorEnd M V
      let Y := log (y:ℝ)
      let u := log (X:ℝ)/Y
      64≤e → 0<X → rootScale N/4096≤u → u≤(17/10000:ℝ)*rootScale N → u≤Y → Y≤u^4 →
      ((V:ℝ)^2/q)*((1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))) ≤ childReference q y M V := by
  obtain ⟨u0,cofactor⟩ := FifthSharpDensity.fromIndex rh (17/10000) (1/100000) (by norm_num) (by norm_num)
  obtain ⟨v0,count⟩ := eventually_atTop.mp (numeratorFromRH rh)
  obtain ⟨denMin,denominators⟩ := eventually_atTop.mp (MainInternalRational.largeDen rh)
  let minV := max 32 denMin
  refine ⟨minV,?_⟩
  have width : Rate (X:=fun _=>Unit) 0 (fun N _=>N.size) := Rate.bits
  filter_upwards [cofactor,width.bound (2/100000) (by norm_num),
    scaleTop.eventually_ge_atTop (4096*max u0 v0),timeTop.eventually_ge_atTop 1000] with N smooth size large time
  intro M V q wide Mp qp qLog Vlog e y X Y u e64 Xp ulo uhi uy yu
  have a : max u0 v0≤rootScale N/4096 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).mpr (by simpa only [mul_comm] using large)
  have limit := a.trans ulo
  have yp : 1<y := by change 1<2^e; exact one_lt_pow₀ (by decide) (by omega)
  have Yp : 0<Y := log_pos (Nat.one_lt_cast.mpr yp)
  have xp : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have same : exp (u*Y)=(X:ℝ) := by dsimp only [u]; rw [div_mul_cancel₀ _ Yp.ne',exp_log xp]
  have cost := smooth u e ((le_max_left _ _).trans limit) uhi e64 uy yu
  let c := exp (-(((17/10000:ℝ)/3+1/100000)*H N))
  change c≤SmoothRatios.Ψ y (exp (u*Y))/exp (u*Y) at cost
  rw [same] at cost
  have Xeq : tops M V 1=X := by simp [tops,X,numeratorEnd]
  have supply := (count u ((le_max_right _ _).trans limit) e M V 1 e64 uy yu
    (by rw [Xeq]; exact same.symm)).1
  rw [Xeq] at supply
  change SmoothRatios.Ψ y (X:ℝ)/8≤((nums y M V 1).card:ℝ) at supply
  have n0 : (X:ℝ)*c/8≤((nums y M V 1).card:ℝ) := by
    have k := (le_div_iff₀ xp).mp cost
    linarith only [k,supply]
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp.pos
  have qBig : 16/c≤(q:ℝ) := by
    have cp : 0<c := exp_pos _
    apply (log_le_log_iff (div_pos (by norm_num) cp) q0).mp
    rw [log_div (by norm_num) cp.ne']
    dsimp only [c]
    rw [log_exp]
    linarith only [qLog,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have drop : ((X/q:ℕ):ℝ)≤(X:ℝ)*c/16 := calc
    _ ≤ (X:ℝ)/q := Nat.cast_div_le
    _ ≤ (X:ℝ)/(16/c) := div_le_div_of_nonneg_left xp.le (by positivity) qBig
    _ = _ := by field_simp [show c≠0 from (exp_pos _).ne']
  have pruned : ((nums y M V 1).card:ℝ)≤(childNumerators q y M V).card+((X/q:ℕ):ℝ) := by
    exact_mod_cast MainInternalRational.deleteOne q y M V qp
  have n1 : (X:ℝ)*c/16≤((childNumerators q y M V).card:ℝ) := by linarith only [pruned,drop,n0]
  have Xlo : (M:ℝ)*V/16≤X := by simpa only [Xeq,Nat.cast_one,mul_one] using topLower M V 1 (Xeq.symm ▸ Xp)
  have numerator := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Xlo (exp_pos _).le)
    (by norm_num : (0:ℝ)≤16)).trans n1
  change (M:ℝ)*V/16*c/16≤((childNumerators q y M V).card:ℝ) at numerator
  have den := denominators V ((le_max_right _ _).trans wide) q qp
  have vl : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le ((le_max_left _ _).trans wide)))
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have raw : (V:ℝ)^2/q*(c/(4096*log (V:ℝ)))≤childReference q y M V := by
    unfold childReference
    have both := mul_le_mul numerator den (by positivity) (Nat.cast_nonneg _)
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right both (mul_pos q0 mp).le)
    field_simp [q0.ne',mp.ne',vl.ne']
    ring
  have hlen : log (V:ℝ)≤exp ((2/100000:ℝ)*H N) := Vlog.trans (by simpa only [zero_add] using size ())
  have req : (1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))≤c/(4096*log (V:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hlen (exp_pos (-((6/10000:ℝ)*H N))).le
    rw [←exp_add] at h
    have slack : -((6/10000:ℝ)*H N)+(2/100000:ℝ)*H N≤-(((17/10000:ℝ)/3+1/100000)*H N) := by
      linarith only [time]
    have bound := h.trans (exp_le_exp.mpr slack)
    change _≤c at bound
    nlinarith only [bound]
  exact (mul_le_mul_of_nonneg_left req (by positivity)).trans raw

end MainMarkedRationalPriceCm

#print axioms MainMarkedRationalPriceCm.relative
