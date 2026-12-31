/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FifthSharpDensity
public import AuxiliaryRationalNumerators
import all FifthSharpDensity
import all AuxiliaryRationalNumerators

@[expose] public section

/-! The upper smooth-density bound used to censor rational carriers.
The index is bounded above and below at its actual input scale. -/
noncomputable section
namespace NarrowCensusDensityCm

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Classical Topology

set_option maxRecDepth 26500
set_option maxHeartbeats 5100000

theorem fromIndex (rh : RiemannHypothesis) {c C ε : ℝ}
    (cp : 0<c) (Cp : 0<C) (ep : 0<ε) :
    ∃ u₀ : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (u : ℝ) (e : ℕ), u₀≤u →
      c*rootScale N≤u → u≤C*rootScale N → 64≤e →
      let y : ℕ := 2^e
      let Y := log (y:ℝ)
      let X := exp (u*Y)
      u≤Y → Y≤u^4 →
      SmoothRatios.Ψ y X/X≤exp (-((c/3-ε)*H N)) := by
  let η := min ε (c/6)
  have ηp : 0<η := lt_min ep (by positivity)
  have ηε : η≤ε := min_le_left _ _
  have ηc : η≤c/6 := min_le_right _ _
  obtain ⟨U,law⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  refine ⟨max 1 U,?_⟩
  filter_upwards [geometry,FifthSharpDensity.overhead ((530-log c)/2) (η/(2*c))
    (div_pos ηp (by positivity)),lamTop.eventually_ge_atTop (2*log (8*C))]
    with N geo small lamBig
  intro u e large ul uh wide y Y X uy yu
  have up := zero_lt_one.trans_le ((le_max_left _ _).trans large)
  have lp := zero_lt_one.trans_le geo.2.1
  have rootp : 0<rootScale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have Hp : 0<H N := mul_pos rootp lp
  have logRoot : log (rootScale N)=(lam N-log (lam N))/3 := by
    have positive : 0<log (N:ℝ) := by
      have eq : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
      exact eq ▸ mul_pos (zero_lt_one.trans_le geo.1) lp
    rw [rootScale,log_rpow (zero_lt_one.trans_le geo.1),D,log_div positive.ne' lp.ne']
    change 1/3*(lam N-log (lam N))=_
    ring
  have lower := log_le_log (mul_pos cp rootp) ul
  have upper := log_le_log up uh
  rw [log_mul cp.ne' rootp.ne',logRoot] at lower
  rw [log_mul Cp.ne' rootp.ne',logRoot] at upper
  have lCap : TiltedPrimeBand.L u≤lam N := by
    unfold TiltedPrimeBand.L
    rw [log_mul (by norm_num : (8:ℝ)≠0) up.ne']
    rw [log_mul (by norm_num : (8:ℝ)≠0) Cp.ne'] at lamBig
    linarith only [upper,lamBig,lp,log_nonneg geo.2.1]
  have lpos : 0<TiltedPrimeBand.L u := log_pos (by
    have one : 1≤u := (le_max_left _ _).trans large
    change 1<8*u
    linarith)
  have logL := log_le_log lpos lCap
  have overhead : 530-log c+(4/3:ℝ)*log (lam N)≤(η/c)*lam N := by
    have eq : 2*(η/(2*c)*lam N)=(η/c)*lam N := by ring
    linarith only [small,eq,log_nonneg geo.2.1]
  have gain : (1/3-η/c)*lam N≤log u-(530+log (TiltedPrimeBand.L u)) := by
    linarith only [lower,logL,overhead,show η/c*lam N=η/c*lam N from rfl]
  have sign : 0≤1/3-η/c := by
    have a := (div_le_iff₀ cp).mpr (show η≤(1/6:ℝ)*c by linarith only [ηc])
    linarith only [a]
  have scaled := mul_le_mul_of_nonneg_left gain up.le
  have scaledLow := mul_le_mul_of_nonneg_right ul (mul_nonneg sign lp.le)
  have eq : c*rootScale N*((1/3-η/c)*lam N)=(c/3-η)*H N := by
    change c*rootScale N*((1/3-η/c)*lam N)=(c/3-η)*(rootScale N*lam N)
    field_simp [cp.ne']
  rw [eq] at scaledLow
  have law' := law u ((le_max_right _ _).trans large) e wide uy yu
  change |log (SmoothRatios.Ψ y X/X)+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at law'
  have ratio : 0<SmoothRatios.Ψ y X/X := div_pos
    (SmoothRatios.positive (one_le_exp (mul_nonneg up.le (up.trans_le uy).le))) (exp_pos _)
  have bound : log (SmoothRatios.Ψ y X/X)≤-((c/3-ε)*H N) := by
    nlinarith only [(abs_le.mp law').2,scaled,scaledLow,mul_le_mul_of_nonneg_right ηε Hp.le]
  exact (log_le_iff_le_exp ratio).mp bound

theorem uniform (rh : RiemannHypothesis) (a b ε : ℝ) (ap : 0<a) (bp : 0<b) (ep : 0<ε)
    (lo hi : ℕ→ℝ) (e : ℕ→ℕ)
    (loScale : Tendsto (fun N=>lo N/workScale N) atTop (𝓝 a))
    (hiScale : Tendsto (fun N=>hi N/workScale N) atTop (𝓝 a))
    (yScale : Tendsto (fun N=>AuxiliaryUniformDensity.Y e N/H N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop,∀ z : ℝ,0<z → lo N≤log z → log z≤hi N →
      SmoothRatios.Ψ (2^(e N)) z/z≤exp (-((a/(3*b)-ε)*H N)) := by
  let d := min (a/b/2) (3*ε/2)
  let c := a/b-d
  let C := a/b+ε
  have ab := div_pos ap bp
  have dp : 0<d := lt_min (half_pos ab) (by positivity)
  have cp : 0<c := by
    have h : d≤a/b/2 := min_le_left _ _
    dsimp only [c]
    linarith only [h,ab]
  obtain ⟨T,major⟩ := fromIndex rh cp (add_pos ab ep : 0<C) (half_pos ep)
  have low := (loScale.div yScale bp.ne').eventually
    (lt_mem_nhds (show c<a/b by dsimp only [c]; linarith only [dp]))
  have positive := yScale.eventually (lt_mem_nhds bp)
  filter_upwards [major,AuxiliaryUniformDensity.axes a b ε T ap bp ep lo hi e loScale hiScale yScale,
    low,positive,timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with N law axes l y Hp rootp
  intro z zp zl zh
  let Y := AuxiliaryUniformDensity.Y e N
  let u := AuxiliaryUniformDensity.index e N z
  have yp : 0<Y := by simpa only [zero_mul] using (lt_div_iff₀ Hp).mp y
  have normalize : (lo N/workScale N)/(Y/H N)=(lo N/Y)/rootScale N := by
    change (lo N/(rootScale N*H N))/(Y/H N)=_
    field_simp [rootp.ne',Hp.ne',yp.ne']
  change c<(lo N/workScale N)/(Y/H N) at l
  rw [normalize] at l
  have ul : c*rootScale N≤u := ((lt_div_iff₀ rootp).mp l).le.trans (div_le_div_of_nonneg_right zl yp.le)
  obtain ⟨bits,thres,uc,uy,yu,eq⟩ := axes z zp zl zh
  have density := law u (e N) thres ul uc bits uy yu
  change SmoothRatios.Ψ (2^(e N)) (exp (u*Y))/exp (u*Y)≤_ at density
  rw [←eq] at density
  apply density.trans (exp_le_exp.mpr ?_)
  have cap : d≤3*ε/2 := min_le_right _ _
  have eqb : a/(3*b)=a/b/3 := by ring
  rw [eqb]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith only [cap]) Hp.le)

theorem numerator (rh : RiemannHypothesis) (δ E δa A δr R ε : ℝ)
    (dp : 0<δ) (ep : 0<E) (da : 0<δa) (ap : 0<A) (dr : 0<δr) (rp : 0<R) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,0<p → p≤AuxiliaryPrintedScales.alphabet δr R N →
      let m := AuxiliaryPrintedScales.height δ N
      let V := AuxiliaryPrintedScales.alphabet δ E N
      let y := AuxiliaryPrintedScales.alphabet δa A N
      let z := tops m V p
      0<z ∧ SmoothRatios.Ψ y z≤(z:ℝ)*exp (-((1/δ/(3*A)-ε)*H N)) := by
  open AuxiliaryRationalNumerators AuxiliaryPrintedScales in
  have density := uniform rh (1/δ) A ε (one_div_pos.mpr dp) ap slack (lower δ E (R+1))
    (upper δ E) (bits δa A) (scales δ E (R+1) dp ep).1 (scales δ E (R+1) dp ep).2
    (alphabetScale δa A da ap)
  open AuxiliaryRationalNumerators in
  filter_upwards [density,endpoint δ E (R+1) dp ep,AuxiliaryPointDensity.cap δr R dr rp]
    with N law win paid
  intro p pp hi m V y z
  obtain ⟨zp,zl,zu⟩ := win p pp (paid p pp hi)
  have h := law z (Nat.cast_pos.mpr zp) zl zu
  refine ⟨zp,?_⟩
  have bound := (div_le_iff₀ (Nat.cast_pos.mpr zp)).mp h
  have yEq : y = 2^AuxiliaryPrintedScales.bits δa A N := rfl
  rw [yEq]
  simpa only [mul_comm] using bound

end NarrowCensusDensityCm

#print axioms NarrowCensusDensityCm.fromIndex
#print axioms NarrowCensusDensityCm.numerator
