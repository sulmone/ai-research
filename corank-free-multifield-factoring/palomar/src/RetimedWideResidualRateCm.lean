/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LateAuxiliaryResidualRates
public import LateAuxiliaryRates
import all LateAuxiliaryResidualRates
import all LateAuxiliaryRates

@[expose] public section

/-! Pay the exact retimed diagonal and ordered close-pair charges
under a positive exponential lower bound on the reference sum. -/
noncomputable section
namespace RetimedWideResidualRateCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (mesh)
open scoped Topology

set_option maxRecDepth 18000
set_option maxHeartbeats 6700000

def diag (N : ℕ) : ℝ :=
  8*(LateAuxiliaryResidualSites.price N*(2*(N.size:ℝ)+3)+2)+1+exp (9000*L N)

def near (N : ℕ) : ℝ :=
  8*((LateAuxiliaryResidualSites.price N)^2+2)+1+(exp (9000*L N))^2

def cellCost : ℝ := 52*(2097154:ℝ)^2

theorem polynomial : ∀ᶠ N : ℕ in atTop,
    0≤diag N ∧ diag N≤(D N)^(650020:ℝ) ∧
    0≤near N ∧ near N*(exp (68*L N))^2≤(D N)^(650272:ℝ) := by
  filter_upwards [LateAuxiliaryResidualRates.polynomial,OriginalMainProxyRadial.sizePrice,
    Dtop.eventually_ge_atTop (32:ℝ)] with N base size big
  let x := D N
  let U := LateAuxiliaryResidualSites.price N
  have x1 : 1≤x := (by norm_num : (1:ℝ)≤32).trans big
  have x2 : 2≤x := (by norm_num : (2:ℝ)≤32).trans big
  have xp := zero_lt_one.trans_le x1
  have U0 : 0≤U := by unfold U LateAuxiliaryResidualSites.price; positivity
  have Dlog : L N≤2*log x := by
    change log (2*x)≤_
    rw [log_mul (by norm_num : (2:ℝ)≠0) xp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) x2]
  have cap : exp (9000*L N)≤x^(18000:ℝ) := by
    rw [rpow_def_of_pos xp]
    exact exp_le_exp.mpr (by linarith only [Dlog])
  have ratio : exp (68*L N)≤x^(136:ℝ) := by
    rw [rpow_def_of_pos xp]
    exact exp_le_exp.mpr (by linarith only [Dlog])
  have sizeD : (N.size:ℝ)≤x^(6:ℝ) := by
    apply size.trans
    rw [rpow_def_of_pos xp]
    exact exp_le_exp.mpr (by linarith only [Dlog])
  have x6 : 1≤x^(6:ℝ) := one_le_rpow x1 (by norm_num)
  have x20 : 32*x^(6:ℝ)≤x^(20:ℝ) := calc
    _ ≤ x*x^(6:ℝ) := mul_le_mul_of_nonneg_right big (rpow_nonneg xp.le _)
    _ = x^(7:ℝ) := by
      conv_lhs => arg 1; rw [←rpow_one x]
      rw [←rpow_add xp]
      norm_num
    _ ≤ _ := rpow_le_rpow_of_exponent_le x1 (by norm_num)
  let F := 16*((N.size:ℝ)+1)
  have F1 : 1≤F := by dsimp only [F]; linarith only [Nat.cast_nonneg (α:=ℝ) N.size]
  have Fbound : F≤x^(20:ℝ) := by
    apply le_trans _ x20
    dsimp only [F]
    linarith only [sizeD,x6]
  have diagScale : diag N≤F*LateAuxiliaryResidualSites.diagCost N := by
    change 8*(U*(2*(N.size:ℝ)+3)+2)+1+exp (9000*L N) ≤ F*(4*U+1+x^(18000:ℝ))
    have u := mul_nonneg (show 0≤(N.size:ℝ) by positivity) U0
    have c := mul_nonneg (show 0≤F-1 by linarith only [F1]) (rpow_nonneg xp.le (18000:ℝ))
    have s : (1:ℝ)≤U := by
      unfold U LateAuxiliaryResidualSites.price
      exact le_add_of_nonneg_left (by positivity)
    dsimp only [F] at *
    nlinarith only [cap,u,c,s,Nat.cast_nonneg (α:=ℝ) N.size]
  have diagCost0 : 0≤LateAuxiliaryResidualSites.diagCost N :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) U0) zero_le_one) (rpow_nonneg xp.le _)
  have diagB := diagScale.trans (mul_le_mul Fbound base.1 diagCost0 (rpow_nonneg xp.le _))
  rw [←rpow_add xp] at diagB
  norm_num only [show (20:ℝ)+650000=650020 by norm_num] at diagB
  have near0 : 0≤near N := by unfold near; positivity
  have nearB : near N≤LateAuxiliaryResidualSites.pairCost N := by
    have paid := pow_le_pow_left₀ (exp_pos _).le cap 2
    unfold near LateAuxiliaryResidualSites.pairCost
    linarith only [paid]
  have multiple := mul_le_mul (nearB.trans base.2) (pow_le_pow_left₀ (exp_pos _).le ratio 2)
    (sq_nonneg _) (rpow_nonneg xp.le _)
  rw [pow_two (x^(136:ℝ)),←rpow_add xp,←rpow_add xp] at multiple
  norm_num only [show (650000:ℝ)+(136+136)=650272 by norm_num] at multiple
  exact ⟨by unfold diag; positivity,diagB,near0,multiple⟩

theorem rate (η : ℝ) (ηp : 0<η) : ∀ᶠ N : ℕ in atTop,∀ a c : ℝ, exp (η*H N)≤a →
    c≤cellCost*(exp (68*L N))^2*a^2/(mesh N:ℝ) →
    (diag N*a+near N*c+LateAuxiliaryResidualSquare.separatedCost N*a^2)/a^2≤
      3*(D N)^(-7*B N) := by
  have cellPos : 0<cellCost := by unfold cellCost; positivity
  filter_upwards [polynomial,LateAuxiliaryResidualRates.separated,
    LateAuxiliaryRates.expPrice 1 650020 η one_pos (by norm_num) ηp,
    LateAuxiliaryRates.meshPrice cellCost 650272 cellPos (by norm_num),
    FifthOwnRationalPopulation.meshRanges,IntegerInputScales.geometry] with
    N poly separated diagonal close grid geom
  intro a c ap cl
  have a0 := (exp_pos _).trans_le ap
  have a2 := sq_pos_of_pos a0
  have J0 : 0≤(mesh N:ℝ) := Nat.cast_nonneg _
  have d : diag N/a≤(D N)^(-7*B N) := calc
    _ ≤ (D N)^(650020:ℝ)/a := div_le_div_of_nonneg_right poly.2.1 a0.le
    _ ≤ (D N)^(650020:ℝ)/exp (η*H N) :=
      div_le_div_of_nonneg_left (rpow_nonneg (zero_le_one.trans geom.1) _) (exp_pos _) ap
    _ = 1*(D N)^(650020:ℝ)*exp (-η*H N) := by rw [one_mul,neg_mul,exp_neg,div_eq_mul_inv]
    _ ≤ _ := diagonal
  have c' : near N*c≤(D N)^(-7*B N)*a^2 := by
    apply (mul_le_mul_of_nonneg_left cl poly.2.2.1).trans
    rw [show near N*(cellCost*(exp (68*L N))^2*a^2/(mesh N:ℝ)) =
      (cellCost*(near N*(exp (68*L N))^2)/(mesh N:ℝ))*a^2 by ring]
    apply mul_le_mul_of_nonneg_right _ a2.le
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left poly.2.2.2 cellPos.le) J0).trans close
  have s0 : 0≤LateAuxiliaryResidualSquare.separatedCost N :=
    add_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (rpow_nonneg (zero_le_one.trans geom.1) _)
  have b : LateAuxiliaryResidualSquare.separatedCost N≤(D N)^(-7*B N) := by
    linarith only [separated,s0]
  have d' := mul_le_mul_of_nonneg_right ((div_le_iff₀ a0).mp d) a0.le
  have b' := mul_le_mul_of_nonneg_right b a2.le
  apply (div_le_iff₀ a2).mpr
  nlinarith only [d',c',b']

end RetimedWideResidualRateCm

#print axioms RetimedWideResidualRateCm.rate
