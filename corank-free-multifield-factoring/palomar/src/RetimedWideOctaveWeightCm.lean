/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctaveAnchorCm
public import RetimedWideRationalRatioCm

@[expose] public section

/-! Scale the actual reciprocal parent weights by one deterministic
anchor for the entire entered octave. -/
noncomputable section
namespace RetimedWideOctaveWeightCm

open Filter Real Finset IntegerInputScales ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthOwnRationalPopulation (timeTop)
open RetimedWideGeometryCm (degreeRate rationalCap rationalLoss)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open AuxiliaryTaggedPopulation (reference)
open RetimedWideOctaveAnchorCm (anchor density)
open scoped Topology Classical

set_option maxRecDepth 19000
set_option maxHeartbeats 6400000

theorem anchor_floor (rh : RiemannHypothesis) {β W Yc dc K ε : ℝ}
    (lo : 95/100≤β) (geom : Window β W Yc) (cutDegree : 0<dc)
    (cap : 0≤K) (eps : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ P : ℕ,0<P → log (P:ℝ)≤K*H N →
      exp (-((numerator β W/(3*Yc)+ε)*H N))≤density (degreeRate β) W N P (bits dc Yc N) := by
  let d := degreeRate β
  have βp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<d := by unfold d degreeRate; positivity
  have wp := βp.trans_le geom.wide
  have yp := βp.trans_le geom.cutoff
  filter_upwards [AuxiliaryCroppedDensity.endpointDensity rh d W dc Yc K 0 ε dp wp cutDegree yp le_rfl eps,
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop 0,eventually_gt_atTop (0:ℕ)] with N bound Mpos H0 Npos
  intro P Pp Pcap
  let M := height d N
  let V := alphabet d W N
  let X := anchor d W N P
  have vp : 0<V := Nat.pow_pos (by decide)
  have vpR : 0<(V:ℝ) := Nat.cast_pos.mpr vp
  have z := mul_nonneg (Nat.cast_nonneg M : (0:ℝ)≤M) vpR.le
  have hL : (M:ℝ)*(V:ℝ)/8≤((M*V:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact div_le_self z (by norm_num)
  have X0 : 0≤X := by unfold X anchor outer; positivity
  have one : log ((1:ℕ):ℝ)≤K*H N := by simp only [Nat.cast_one,log_one]; exact mul_nonneg cap H0
  have f := bound P (M*V) V 1 1 X Pp (by decide) (Nat.mul_pos Mpos vp)
    hL (Nat.cast_mul M V).le (by linarith only [vpR]) le_rfl zero_le_one le_rfl Pcap one
    (by simp only [Nat.cast_one,div_one,rpow_zero,mul_one]; change X/2≤X
        exact div_le_self X0 (by norm_num : (1:ℝ)≤2))
    (by simp only [Nat.cast_one,div_one]; exact le_rfl)
  simpa only [density,FixedContentBand.dens,PhysicalSmoothProjection.density,
    Nat.cast_one,div_one,numerator,d,alphabet] using f.2

theorem weight {m μ ρ : ℝ} {l : ℕ}
    (mp : 0< m) (ρp : 0<ρ) (lpos : 0<l)
    (rational : m/4≤(l:ℝ)*μ) :
    let τ := (ρ*μ)/(4*exp 4)
    0<τ ∧ 4/((l:ℝ)*τ)≤(64*exp 4)/(m*ρ) := by
  intro τ
  have lp : 0<(l:ℝ) := Nat.cast_pos.mpr lpos
  have μp : 0<μ := pos_of_mul_pos_right ((div_pos mp (by norm_num)).trans_le rational) lp.le
  have den : 0<(4*exp 4) := mul_pos (by norm_num) (exp_pos _)
  have τp : 0<τ := div_pos (mul_pos ρp μp) den
  refine ⟨τp,?_⟩
  have prod : m*ρ/(16*exp 4)≤(l:ℝ)*τ := by
    have low := mul_le_mul_of_nonneg_left rational (div_nonneg ρp.le den.le)
    exact (calc
      _ = ρ/(4*exp 4)*(m/4) := by ring
      _ ≤ ρ/(4*exp 4)*((l:ℝ)*μ) := low
      _ = _ := by unfold τ; ring)
  calc
    _ ≤ 4/(m*ρ/(16*exp 4)) := div_le_div_of_nonneg_left (by norm_num)
      (div_pos (mul_pos mp ρp) (mul_pos (by norm_num) (exp_pos _))) prod
    _ = _ := by field_simp [mp.ne',ρp.ne']; ring

theorem price : ∀ᶠ N : ℕ in atTop,
    125*64*exp 8*exp (96*L N)≤(D N)^(100:ℝ) := by
  let C := 125*64*exp 8*(2:ℝ)^(96:ℝ)
  have C0 : 0<C := by unfold C; positivity
  filter_upwards [Dtop.eventually_ge_atTop (max 1 C)] with N large
  have D1 : 1≤D N := (le_max_left _ _).trans large
  have Dp := zero_lt_one.trans_le D1
  have eq : 125*64*exp 8*exp (96*L N)=C*(D N)^(96:ℝ) := by
    have e : exp (96*L N)=(2*D N)^(96:ℝ) := by
      rw [rpow_def_of_pos (mul_pos (by norm_num) Dp)]
      change exp (96*log (2*D N))=_
      rw [mul_comm (96:ℝ)]
    rw [e,mul_rpow (by norm_num : (0:ℝ)≤2) Dp.le]
    unfold C
    ring
  rw [eq]
  have grow := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans large) (rpow_nonneg Dp.le (96:ℝ))
  have power : D N*(D N)^(96:ℝ)=(D N)^(97:ℝ) := calc
    _ = (D N)^(1:ℝ)*(D N)^(96:ℝ) := by rw [rpow_one]
    _ = _ := by rw [←rpow_add Dp]; norm_num
  exact (grow.trans_eq power).trans (rpow_le_rpow_of_exponent_le D1 (by norm_num))

end RetimedWideOctaveWeightCm

#print axioms RetimedWideOctaveWeightCm.anchor_floor
#print axioms RetimedWideOctaveWeightCm.weight
#print axioms RetimedWideOctaveWeightCm.price
