/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorPrecision
public import Wave3GAncestorMass

@[expose] public section

noncomputable section
namespace Wave3GExactTilt

open Filter Real IntegerInputScales GaussianFibres AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open CoefficientFibres
open scoped Topology

/-- Pay the two lattice scales in the conditional density ratio
at the same scheduled Gaussian width. -/
theorem ratio (C K : ℝ) (C0 : 0≤C) (K0 : 0≤K) :
    ∀ᶠ N in atTop, ∀ (d₁ d₂ : ℕ) (W₁ W₂ : ℝ),
    d₁≤N.size → d₂≤N.size → 0<W₁ → 0<W₂ →
    W₁≤exp (C*H N) → W₂≤exp (C*H N) →
    let e₁ := thetaError ((noise N:ℝ)/W₁)
    let e₂ := thetaError ((noise N:ℝ)/W₂)
    let low := (1-e₂)^d₂/(1+e₁)^d₁
    let high := (1+e₂)^d₂/(1-e₁)^d₁
    e₁<1 ∧ e₂<1 ∧ high/low-1 ≤ exp (-(K*H N))/4 := by
  filter_upwards [Wave3GAncestorPrecision.tilted C K C0 K0,timeTop.eventually_ge_atTop 0]
    with N tilt H0
  intro d₁ d₂ W₁ W₂ fit₁ fit₂ W₁p W₂p W₁cap W₂cap e₁ e₂ low high
  obtain ⟨e10,e11,b1⟩ := tilt d₁ W₁ fit₁ W₁p W₁cap
  obtain ⟨e20,e21,b2⟩ := tilt d₂ W₂ fit₂ W₂p W₂cap
  let P := (1+e₁)^d₁/(1-e₁)^d₁
  let Q := (1+e₂)^d₂/(1-e₂)^d₂
  let δ := exp (-(K*H N))/16
  have P0 : 0≤P := div_nonneg (pow_nonneg (by linarith only [e10]) _) (pow_nonneg (sub_nonneg.mpr e11.le) _)
  have Q0 : 0≤Q := div_nonneg (pow_nonneg (by linarith only [e20]) _) (pow_nonneg (sub_nonneg.mpr e21.le) _)
  have δ0 : 0≤δ := (div_pos (exp_pos _) (by norm_num)).le
  have δ1 : δ≤1 := (div_le_div_of_nonneg_right (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg K0 H0))) (by norm_num)).trans (by norm_num)
  have P1 : P≤1+δ := by change P-1≤δ at b1; linarith only [b1]
  have Q1 : Q≤1+δ := by change Q-1≤δ at b2; linarith only [b2]
  have eq : high/low=P*Q := by
    dsimp only [high,low,P,Q]
    field_simp [pow_ne_zero _ (sub_pos.mpr e11).ne',pow_ne_zero _ (sub_pos.mpr e21).ne',
      pow_ne_zero _ (by linarith only [e10] : (1:ℝ)+e₁≠0)]
  rw [eq]
  have p := mul_le_mul P1 Q1 Q0 (by linarith only [δ0])
  have sq := mul_le_mul_of_nonneg_right δ1 δ0
  refine ⟨e11,e21,?_⟩
  rw [show exp (-(K*H N))/4=4*δ by dsimp only [δ]; ring]
  nlinarith only [p,sq,δ0]

/-- A reached central ancestor supplies a mass floor for its exact
finite fibre. The rounded-tape error fits any fixed time exponent. -/
theorem finite_floor (K : ℝ) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (c₀ : Fin (n+2)→ℤ), n+2≤N.size →
    ‖coefficientVector c₀‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
    let E := {c | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c =
      Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c₀}
    let floor := exp (-(5*(N.size:ℝ)^4))
    floor≤OriginalSignedRootTape.mass (noise N) E ∧
    4*exp (-(N.size:ℝ)^10)≤floor ∧
    8*exp (-(N.size:ℝ)^10)/floor≤exp (-(K*H N)) := by
  have bits : Tendsto (fun N : ℕ => (N.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp InputDegreeScale.sizeTop
  filter_upwards [bits.eventually_ge_atTop (K+64),AuxiliaryActualRootLaw.wide 1 zero_lt_one]
    with N big wide
  intro n Q r f v c₀ fit central E floor
  let j := (N.size:ℝ)
  have j64 : 64≤j := by linarith only [big,K0]
  have j1 : 1≤j := by linarith only [j64]
  have j0 : 0<j := by linarith only [j64]
  have size : 64≤N.size := by dsimp only [j] at j64; exact_mod_cast j64
  have σp : 0<noise N := Nat.pow_pos (by decide)
  have w : ⌈sqrt j⌉₊ ≤ N.size := Nat.ceil_le.mpr
    ((sqrt_le_iff).mpr ⟨j0.le,le_self_pow₀ j1 (by decide)⟩)
  have castW : (⌈sqrt j⌉₊:ℝ)≤j := Nat.cast_le.mpr w
  have log2Le := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log2Ge := log_nonneg (by norm_num : (1:ℝ)≤2)
  have wbound : log (2*(noise N:ℝ))≤j^2 := by
    rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr σp.ne')]
    simp only [noise,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have pay := mul_le_mul castW (show log 2≤1 by linarith only [log2Le]) log2Ge j0.le
    have sq := mul_le_mul_of_nonneg_right j64 j0.le
    nlinarith only [pay,sq,j64,log2Le]
  have Hle : H N≤j := by
    have z : H N≤sqrt j := by simpa only [one_mul] using wide
    exact z.trans ((sqrt_le_iff).mpr ⟨j0.le,le_self_pow₀ j1 (by decide)⟩)
  have j4 : 1≤j^4 := one_le_pow₀ j1
  have log8 : log 8≤7 := by
    simpa only [show (8:ℝ)-1=7 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have l4 : log 4≤log 8 := log_le_log (by norm_num) (by norm_num)
  have powers : j^4≤j^10/20 := by
    rw [show (10:ℕ)=6+4 by decide,pow_add]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<20)).mpr
    have b := (show (20:ℝ)≤j by linarith only [j64]).trans (le_self_pow₀ j1 (by decide : 6≠0))
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right b (pow_nonneg j0.le 4)
  have Hcost : K*H N≤j^4 := by
    have k : K≤j := by linarith only [big]
    exact ((mul_le_mul_of_nonneg_left Hle K0).trans
      (mul_le_mul_of_nonneg_right k j0.le)).trans (by
      simpa only [pow_two] using
        (pow_le_pow_right₀ j1 (by decide : 2≤4) : j^2≤j^4))
  refine ⟨Wave3GAncestorMass.central_fibre_mass f v c₀ N.size (noise N) size σp fit wbound central,?_ ,?_⟩
  · change 4*exp (-j^10)≤exp (-(5*j^4))
    rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_add,exp_le_exp]
    linarith only [l4,log8,powers,j4]
  · change 8*exp (-j^10)/exp (-(5*j^4))≤exp (-(K*H N))
    rw [←exp_log (by norm_num : (0:ℝ)<8),←exp_add,←exp_sub,exp_le_exp]
    linarith only [log8,powers,j4,Hcost]

end Wave3GExactTilt

#print axioms Wave3GExactTilt.ratio

#print axioms Wave3GExactTilt.finite_floor
