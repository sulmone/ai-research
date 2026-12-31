module

public import FifthSharpDensity
public import AuxiliaryTaggedPopulation
public import BitYBackendRate
import all FifthSharpDensity
import all AuxiliaryTaggedPopulation
import all BitYBackendRate

@[expose] public section

/-! The source rational carrier pays the padded raw rank relative to the
actual retained tag, not a common upper endpoint. -/
noncomputable section
namespace MainTenSourceRelativeCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryTaggedPopulation (topLower)
open BitYBackend (Rate)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 3500000

theorem relative (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ M V p : ℕ, 0<M → 32≤V → 0<p →
      primePrice V ≤ (V:ℝ)/32 → log (V:ℝ)≤N.size →
      let e := rationalBits N
      let y := rationalCutoff N
      let X := tops M V p
      let Y := log (y:ℝ)
      let u := log (X:ℝ)/Y
      64≤e → 0<X → rootScale N/4096≤u → u≤(17/10000:ℝ)*rootScale N → u≤Y → Y≤u^4 →
      (V:ℝ)^2/p * ((1/1024:ℝ)*exp (-((6/10000:ℝ)*H N))) ≤ reference y M V p := by
  obtain ⟨u0,cofactors⟩ := FifthSharpDensity.fromIndex rh (17/10000) (1/100000) (by norm_num) (by norm_num)
  obtain ⟨v0,numerators⟩ := eventually_atTop.mp (numeratorFromRH rh)
  have width : Rate (X:=fun _=>Unit) 0 (fun N _ => N.size) := Rate.bits
  filter_upwards [cofactors,width.bound (2/100000) (by norm_num),
    scaleTop.eventually_ge_atTop (4096*max u0 v0),timeTop.eventually_gt_atTop 0]
    with N smooth small large Hp
  intro M V p Mp V32 pp err Vlog e y X Y u e64 X0 ulo uhi uy yu
  have a : max u0 v0 ≤ rootScale N/4096 :=
    (le_div_iff₀ (by norm_num : (0:ℝ)<4096)).mpr (by simpa only [mul_comm] using large)
  have enough := a.trans ulo
  have yp : 1 < y := by
    change 1 < 2^e
    exact one_lt_pow₀ (by decide) (by omega)
  have Yp : 0<Y := log_pos (Nat.one_lt_cast.mpr yp)
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr X0
  have same : exp (u*Y) = (X:ℝ) := by dsimp [u]; rw [div_mul_cancel₀ _ Yp.ne',exp_log Xp]
  have hit := smooth u e ((le_max_left _ _).trans enough) uhi e64 uy yu
  change exp (-(((17/10000:ℝ)/3+1/100000)*H N)) ≤ SmoothRatios.Ψ y (exp (u*Y))/exp (u*Y) at hit
  rw [same] at hit
  have count := (numerators u ((le_max_right _ _).trans enough) e M V p e64 uy yu same.symm).1
  change SmoothRatios.Ψ y X/8 ≤ ((nums y M V p).card:ℝ) at count
  have pp' : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (by omega)
  have vl : 0<log (V:ℝ) := log_pos (Nat.one_lt_cast.mpr (by omega))
  let c := exp (-(((17/10000:ℝ)/3+1/100000)*H N))
  have numerator : (M:ℝ)*V/(16*p)*c/8 ≤ ((nums y M V p).card:ℝ) := by
    have step : (M:ℝ)*V/(16*p)*c ≤ (X:ℝ)*c :=
      mul_le_mul_of_nonneg_right (topLower M V p X0) (exp_pos _).le
    have density : (X:ℝ)*c ≤ SmoothRatios.Ψ y (X:ℝ) := by
      simpa only [c,mul_comm] using (le_div_iff₀ Xp).mp hit
    exact (div_le_div_of_nonneg_right (step.trans density) (by norm_num)).trans count
  have denominator := denominatorCount rh V32 err
  have raw : (V:ℝ)^2/p * (c/(1024*log (V:ℝ))) ≤ reference y M V p := by
    unfold reference
    have a := mul_le_mul numerator denominator (div_nonneg vp.le (by positivity)) (Nat.cast_nonneg _)
    refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right a mp.le)
    field_simp [pp'.ne',mp.ne',vl.ne']
    ring
  have hlen : log (V:ℝ) ≤ exp ((2/100000:ℝ)*H N) := Vlog.trans (by simpa only [zero_add] using small ())
  have req : ((1/1024:ℝ)*exp (-((6/10000:ℝ)*H N))) ≤ c/(1024*log (V:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hlen (exp_pos (-((6/10000:ℝ)*H N))).le
    rw [←exp_add] at h
    have slack : -((6/10000:ℝ)*H N)+(2/100000:ℝ)*H N ≤ -(((17/10000:ℝ)/3+1/100000)*H N) := by
      linarith only [Hp.le]
    have cost : exp (-((6/10000:ℝ)*H N))*log (V:ℝ)≤c := h.trans (exp_le_exp.mpr slack)
    nlinarith only [cost]
  exact (mul_le_mul_of_nonneg_left req (by positivity)).trans raw

end MainTenSourceRelativeCm

#print axioms MainTenSourceRelativeCm.relative
