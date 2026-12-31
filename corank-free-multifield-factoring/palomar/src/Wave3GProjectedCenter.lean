/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedAngle
public import Wave3GProjectedTailPrice
public import FifthBaseCenter
import all FifthBaseCenter

@[expose] public section

noncomputable section
namespace Wave3GProjectedCenter

open Real CoefficientFibres EvaluationPlane KernelSmoothing Filter IntegerInputScales
open scoped RealInnerProductSpace Topology
set_option maxHeartbeats 1300000

/-- The exact source value contributes the Gaussian regression term
in the center. On the retained slope strip it fits into half of the
physical radius used by the signed windows. -/
theorem central (n : ℕ) (a t : ℝ) (an : |a|≤1) (tn : |t|≤11/12)
    (c : Space (n+3)) (j σ base stretch divisor : ℝ)
    (j2 : 2≤j) (σp : 0<σ) (divisorP : 0<divisor)
    (largest : ‖c‖≤σ*j^2) (baseBound : |base|≤σ*|stretch|) (sep : 1/j^4≤|t-a|) :
    let U := row (n+3) a
    let V := row (n+3) t
    let C := base/divisor+(stretch/divisor)*(coefficient U V*⟪U,c⟫)
    let T := σ*(|stretch|/divisor)*‖remove U V‖
    |C|≤(8*j^11*T)/2 := by
  intro U V C T
  have Up : 0<‖U‖ := norm_pos_iff.mpr (rowNonzero (n+1) a)
  have j1 : 1≤j := by linarith only [j2]
  have jp : 0<j := by linarith only [j2]
  have v4 : ‖V‖≤4 := by
    have q := rowNorm (n+3) tn
    norm_num at q
    nlinarith only [q,norm_nonneg V]
  have dot : |coefficient U V*⟪U,c⟫|≤4*σ*j^2 := by
    rw [abs_mul,KernelSmoothing.coefficient,abs_div,abs_of_pos (sq_pos_of_pos Up),
      div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos Up)).mpr
    calc
      _ ≤ (‖U‖*‖V‖)*(‖U‖*‖c‖) := mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) (mul_nonneg Up.le (norm_nonneg _))
      _ = (‖V‖*‖c‖)*‖U‖^2 := by ring
      _ ≤ (4*σ*j^2)*‖U‖^2 := mul_le_mul_of_nonneg_right
        ((mul_le_mul v4 largest (norm_nonneg c) (by norm_num)).trans_eq (by ring)) (sq_nonneg _)
  let A := |stretch|/divisor
  have A0 : 0≤A := div_nonneg (abs_nonneg _) divisorP.le
  have Cbound : |C|≤σ*A*(1+4*j^2) := by
    dsimp only [C]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_mul,abs_div,abs_of_pos divisorP]
    have b := div_le_div_of_nonneg_right baseBound divisorP.le
    have d := mul_le_mul_of_nonneg_left dot A0
    change |base|/divisor+(|stretch|/divisor)*|coefficient U V*⟪U,c⟫|≤_
    dsimp only [A] at d ⊢
    linarith only [b,d,show σ*|stretch|/divisor=σ*(|stretch|/divisor) by ring]
  have proj := (Wave3GProjectedAngle.width n a t an (tn.trans (by norm_num))).1
  change |t-a|/2≤‖remove U V‖ at proj
  have scale : 1+4*j^2≤4*j^11*‖remove U V‖ := by
    have q := mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right sep (by norm_num : (0:ℝ)≤2)).trans proj)
      (show 0≤4*j^11 by positivity)
    have j5 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) j2 5
    norm_num only [Nat.reducePow] at j5
    have w : (1:ℝ)≤j^2 := one_le_pow₀ j1
    have q' : 2*j^7≤4*j^11*‖remove U V‖ := by
      have eq : (1/j^4/2)*(4*j^11)=2*j^7 := by field_simp [jp.ne']; ring
      rw [eq,mul_comm (‖remove U V‖)] at q
      exact q
    have big := mul_le_mul_of_nonneg_right j5 (sq_nonneg j)
    have eq : j^5*j^2=j^7 := by ring
    rw [eq] at big
    linarith only [q',big,w]
  exact Cbound.trans ((mul_le_mul_of_nonneg_left scale (mul_nonneg σp.le A0)).trans_eq
    (by dsimp only [T,A];ring))

/-- The loss in physical radius from the mandatory division and
ancestor projection is at most the mandatory factor times a fixed
polynomial in the input length. -/
theorem width_loss (n : ℕ) (a t : ℝ) (a1 : |a|≤1) (t1 : |t|≤11/12)
    (j g : ℝ) (jp : 0<j) (g1 : 1≤g) (sep : 1/j^4≤|t-a|) :
    let V := row (n+3) t
    let U := row (n+3) a
    let loss := g*‖V‖/‖remove U V‖
    1≤loss ∧ loss≤8*g*j^4 := by
  intro V U loss
  have proj := (Wave3GProjectedAngle.width n a t a1 (t1.trans (by norm_num))).1
  change |t-a|/2≤‖remove U V‖ at proj
  have Rpos : 0<‖remove U V‖ :=
    (half_pos ((one_div_pos.mpr (pow_pos jp _)).trans_le sep)).trans_le proj
  have V4 : ‖V‖≤4 := by
    have q := rowNorm (n+3) t1
    change ‖V‖^2≤_ at q
    norm_num at q
    nlinarith only [q,norm_nonneg V]
  have g0 := zero_le_one.trans g1
  constructor
  · apply (one_le_div Rpos).mpr
    exact (remove_contracts U V).trans (le_mul_of_one_le_left (norm_nonneg _) g1)
  · have r := (div_le_div_of_nonneg_right sep (by norm_num : (0:ℝ)≤2)).trans proj
    have lower := mul_le_mul_of_nonneg_left r (show 0≤8*g*j^4 by positivity)
    have eq : (8*g*j^4)*(1/j^4/2)=4*g := by field_simp [jp.ne']; norm_num
    rw [eq] at lower
    apply (div_le_iff₀ Rpos).mpr
    exact (mul_le_mul_of_nonneg_left V4 g0).trans ((mul_comm g 4) ▸ lower)

/-- The sampled field digits satisfy the sharp deterministic center
bound before using the outer Gaussian radius. -/
theorem base_digits (c e : ℕ→ℤ) (d N r Q M a b h : ℕ) (σ : ℝ)
    (d1 : 0<d) (Qp : 0<Q) (rq : r≤Q) (QM : Q≤M) (bp : 0<b) (sl : a≤b)
    (cost : (N:ℝ)/(Q:ℝ)^d≤M)
    (anchor : FifthBaseCenter.homogeneous c d (r:ℤ) (Q:ℤ)=N)
    (digits : ∀ j : ℕ,0<j → j≤d → |(c j:ℝ)|≤(Q:ℝ)/2)
    (bits : ∀ j,0≤e j ∧ e j≤1)
    (step : (M:ℝ)*b≤8*(h:ℝ)) (noise : 8*((d:ℝ)+1)*((d:ℝ)+3)≤σ) :
    |((FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) d (a:ℤ) (b:ℤ):ℤ):ℝ)|≤
      σ*(h:ℝ)*(b:ℝ)^(d-1) := by
  have heights := FifthBaseCenter.parityHeight c e d N r Q M Qp rq QM cost anchor digits bits
  have b0 : (0:ℝ)<b := Nat.cast_pos.mpr bp
  have ar : |(a:ℝ)|≤b := by rw [abs_of_nonneg (Nat.cast_nonneg a)];exact_mod_cast sl
  have magnitude := FifthBaseCenter.boxValue (FifthBaseCenter.corrected Q r c e) d (a:ℝ) (b:ℝ)
    (((d:ℝ)+3)*M) b0 ar heights
  have power : (b:ℝ)^d=(b:ℝ)^(d-1)*b := by
    nth_rw 1 [show d=(d-1)+1 by omega]
    rw [pow_succ]
  have K0 : 0≤((d:ℝ)+1)*((d:ℝ)+3) := by positivity
  have raw := mul_le_mul_of_nonneg_left step K0
  have more := mul_le_mul_of_nonneg_right noise (Nat.cast_nonneg h)
  rw [FifthBaseCenter.castHom,Int.cast_natCast,Int.cast_natCast]
  calc
    _ ≤ ((d:ℝ)+1)*(((d:ℝ)+3)*M)*(b:ℝ)^d := magnitude
    _ = (((d:ℝ)+1)*((d:ℝ)+3)*((M:ℝ)*b))*(b:ℝ)^(d-1) := by rw [power];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [raw,more]) (pow_nonneg b0.le _)

/-- Turn the projection and mandatory factor into the fixed
H-scale width-loss charge used by both endpoint and period estimates. -/
theorem width_at_input (K : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∀ (n : ℕ) (a t g : ℝ),|a|≤1 → |t|≤11/12 → 1≤g → log g≤K*H N →
    let J := (N.size:ℝ)
    1/J^4≤|t-a| →
    let U := row (n+3) a
    let V := row (n+3) t
    let loss := g*‖V‖/‖remove U V‖
    0<loss ∧ |log loss|≤(K+1)*H N := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,IntegerInputScales.schedule 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2] with N size sched big
  intro n a t g a1 t1 g1 gLog J sep U V loss
  have Jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le big)
  have gp := zero_lt_one.trans_le g1
  obtain ⟨lower,upper⟩ := width_loss n a t a1 t1 J g Jp g1 sep
  have lossP := zero_lt_one.trans_le lower
  have L16 : 16≤L N := sched.2.1
  have L1 : 1≤L N := by linarith only [L16]
  have h := sched.2.2.2.2.2.2.1
  have q : (L N)^2≤(L N)^16 := pow_le_pow_right₀ L1 (by decide)
  have logCost : 7+12*L N≤H N := by
    have z := mul_nonneg (sub_nonneg.mpr L16) (show 0≤L N by linarith only [L16])
    nlinarith only [q,L16,h,z]
  have Jlog := (log_le_log Jp size).trans_eq (log_exp _)
  have price := log_le_log lossP upper
  change log loss≤log (8*g*J^4) at price
  rw [log_mul (mul_pos (by norm_num) gp).ne' (pow_pos Jp _).ne',log_mul (by norm_num) gp.ne',log_pow] at price
  norm_num only [Nat.cast_ofNat] at price
  have log0 : 0≤log loss := log_nonneg lower
  refine ⟨lossP,?_⟩
  rw [abs_of_nonneg log0]
  linarith only [price,Jlog,gLog,logCost,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

end Wave3GProjectedCenter

#print axioms Wave3GProjectedCenter.central
#print axioms Wave3GProjectedCenter.width_loss
#print axioms Wave3GProjectedCenter.base_digits

#print axioms Wave3GProjectedCenter.width_at_input
