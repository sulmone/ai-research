/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCenteredPrefix
public import MainPrivateArrayTails
import all MainPrivateArrayTails
import all MainPrivatePrefixRate

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCenteredPrefixMass

open Filter Finset Real IntegerInputScales
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow MainPrivateStoppedClassLaw
open MainPrivatePrefixMass (physical_coset_bound lower_class_count)
open MainPrivatePrefixCount (capCost)
open FifthOwnRationalPopulation (timeTop)
open Wave3GPrivateTenCenteredPrefix
open scoped Classical Topology

open private scale_le from MainPrivatePrefixRate

set_option maxHeartbeats 2600000
set_option maxRecDepth 13500

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

private theorem prefix_cap {k : ℕ} (hK : cap (u*v)≤2^k) (J : Finset (Fin 10))
    (forms : ((quotaForms (u*v) J).card:ℝ)≤capCost (u*v)*(∏ j∈J,price (u*v) j))
    (classes : (cap (u*v):ℝ)/(56*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^3)
        ≤ (Fintype.card (Reduced (u*v)):ℝ))
    (capPos : 0<cap (u*v)) (I : Classes u v) :
    singleMass hK (fun T : Classes u v => classEquiv.symm (I*T^2)∈quotaForms (u*v) J) ≤
      896*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^5*(MainPrivateGenusLimit.squareMapCard (u*v):ℝ)*
        (∏ j∈J,price (u*v) j) := by
  let n := u*v
  let a : ℝ := cap n
  let K : ℝ := KalaiOuterAcceptance.scale n
  let g : ℝ := MainPrivateGenusLimit.squareMapCard n
  let P := ∏ j∈J,price n j
  have ap : 0<a := Nat.cast_pos.mpr capPos
  have gp : 0≤g := by dsimp [g]; positivity
  have pp : 0≤P := prod_nonneg (fun j _ => by unfold price; positivity)
  have kp : 0<K+1 := by dsimp [K]; positivity
  have den : 0<a/(56*(K+1)^3) := by positivity
  have val : 0≤16*a*(K+1)^2*P*g := by positivity
  let G : ℝ := Fintype.card (Reduced n)
  have bound := physical_coset_bound hK (quotaForms n J) I
  have nums : ((quotaForms n J).card:ℝ)*g≤16*a*(K+1)^2*P*g :=
    mul_le_mul_of_nonneg_right forms gp
  calc
    _ ≤ ((quotaForms n J).card:ℝ)*g/G := bound
    _ ≤ (16*a*(K+1)^2*P*g)/G := div_le_div_of_nonneg_right nums (by dsimp [G]; positivity)
    _ ≤ (16*a*(K+1)^2*P*g)/(a/(56*(K+1)^3)) := by
      apply (div_le_div_iff₀ (den.trans_le classes) den).mpr
      exact mul_le_mul_of_nonneg_left classes val
    _ = _ := by
      change (16*a*(K+1)^2*P*g)/(a/(56*(K+1)^3)) = 896*(K+1)^5*g*P
      field_simp [ap.ne',kp.ne']
      ring

/-- The physical class sampler visits a fixed ten-screen prefix with
the expected factorial-entropy price. The square-class and binary
acceptance losses are included. -/
theorem prefix_physical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
    ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)], u*v=N →
      ∀ (J : Finset (Fin 10)) (I : Classes u v) (k : ℕ) (hK : cap (u*v)≤2^k),
        singleMass hK (fun T : Classes u v=>classEquiv.symm (I*T^2)∈quotaForms (u*v) J)≤
          exp ((-(J.card:ℝ)*(92/1155)+ε)*H N) := by
  let s := ε/30
  have sp : 0<s := by dsimp only [s]; positivity
  have ep3 : 0<ε/3 := by positivity
  filter_upwards [MainPrivatePrefixMass.lower_class_count rh grh,eventual_ten_quota_count,
    eventually_all.mpr (fun i : Fin 10 => Wave3GPrivateTenEntropy.factorial_price i 8 s
      (by norm_num) sp),
    MainPrivateGenusLimit.eventualCap ep3,
    LateInternalOverhead.polynomial (ε/3) (896*3^5) ep3 (by positivity) 5,
    timeTop.eventually_ge_atTop 0]
    with N classes forms prices genus poly Hp
  intro odd rough u v hu hv eq J I k hK
  subst N
  have up : 2<u := Fact.out
  have vp : 2<v := Fact.out
  have cp : 0<cap (u*v) := Nat.sqrt_pos.mpr (by positivity)
  have raw := prefix_cap hK J (forms rough J) (classes odd) cp I
  have g0 : 0≤(MainPrivateGenusLimit.squareMapCard (u*v):ℝ) := Nat.cast_nonneg _
  have P0 : 0≤∏ j∈J,price (u*v) j := prod_nonneg (fun j _ => by unfold price; positivity)
  have scale : (KalaiOuterAcceptance.scale (u*v):ℝ)+1 ≤ 3*((u*v).size+1) := by
    have b : (KalaiOuterAcceptance.scale (u*v):ℝ)≤(u*v).size+2 := by
      exact_mod_cast scale_le (u*v)
    linarith only [b, (Nat.cast_nonneg (u*v).size : (0:ℝ)≤(u*v).size)]
  have constant : 896*((KalaiOuterAcceptance.scale (u*v):ℝ)+1)^5≤exp ((ε/3)*H (u*v)) := by
    refine le_trans ?_ poly
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale 5) (by norm_num)
  have pprod : (∏ j∈J,price (u*v) j)≤exp ((J.card:ℝ)*(-(92/1155:ℝ)+s)*H (u*v)) := calc
    _ ≤ ∏ _j∈J,exp ((-(92/1155:ℝ)+s)*H (u*v)) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => prices j)
    _ = _ := by rw [prod_const,←exp_nat_mul]; congr 1; ring
  have cJ : (J.card:ℝ)≤10 := by exact_mod_cast (card_le_univ J : J.card≤10)
  have rJ := mul_le_mul_of_nonneg_right cJ sp.le
  calc
    _ ≤ exp ((ε/3)*H (u*v))*exp ((ε/3)*H (u*v))*
        exp ((J.card:ℝ)*(-(92/1155:ℝ)+s)*H (u*v)) :=
      raw.trans (mul_le_mul (mul_le_mul constant (genus rough) g0 (exp_pos _).le)
        pprod P0 (by positivity))
    _ ≤ _ := by
      rw [←exp_add,←exp_add]
      apply exp_le_exp.mpr
      have budget : ε/3+ε/3+(J.card:ℝ)*(-(92/1155:ℝ)+s)≤-(J.card:ℝ)*(92/1155)+ε := by
        dsimp only [s] at rJ ⊢
        linarith only [rJ,show (J.card:ℝ)*(-(92/1155:ℝ)+ε/30)=
          -(J.card:ℝ)*(92/1155)+(J.card:ℝ)*(ε/30) by ring]
      have h := mul_le_mul_of_nonneg_right budget Hp
      linarith only [h]

end Wave3GPrivateTenCenteredPrefixMass

#print axioms Wave3GPrivateTenCenteredPrefixMass.prefix_physical
