/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenReachedArray64
public import Batteries.Tactic.OpenPrivate
import all Wave3GPrivateTenReachedArray64
import all MainPrivateJointSign

@[expose] public section

/-! The array floor needs half the reached field mass to survive the
ten-bin scarcity test. A polynomially priced erasure suffices. -/
noncomputable section
namespace ReachedTenArrayCleanCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenReachedErasure (harmonicBudget scarce scarce_budget)
open Wave3GPrivateTenArray64 (enoughRows visitRoom)
open Wave3GPrivateTenCenteredVisit (raw)
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow
open MainPrivateStoppedClassLaw KalaiPhysicalPrivateRow MainPrivateArrayTails
open MainPrivateJointSign FiniteExpectation
open scoped Classical Topology BigOperators

open private original_good from MainPrivateJointSign

set_option maxHeartbeats 4500000
set_option maxRecDepth 17500

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

open Wave3GPrivateTenReachedArray64 (hit)
open private half_array from Wave3GPrivateTenReachedArray64

theorem clean_of_erasure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C exponent : ℝ) (nonnegative : 0≤C) :
    ∀ᶠ N : ℕ in atTop,Odd N → ∀ (Ω : Type*) (P : Law Ω) (mask : Ω→Mask N),
      harmonicBudget P mask ≤ C*(D N)^(exponent-IntegerInputScales.B N) →
        (1/2:ℝ) ≤ P.prob (fun z=>¬scarce (mask z)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (exponent+6))
  filter_upwards [scarce_budget rh grh,geometry,Dtop.eventually_ge_atTop (768*C),
    (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop m,
    eventually_gt_atTop (0:ℕ)] with N sparse geo large size positive
  intro odd Ω P mask charged
  have dp := zero_lt_one.trans_le geo.1
  have width : (N.size:ℝ)≤3*(D N)^2 := by
    have logWidth := logSize positive
    have product : log (N:ℝ)=D N*lam N :=
      (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
    nlinarith only [logWidth,product,mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le,
      one_le_pow₀ (n:=2) geo.1]
  have rate : exponent+6≤IntegerInputScales.B N := by
    have cast : (m:ℝ)≤N.size.size := Nat.cast_le.mpr size
    have base : (1:ℝ)≤10+N.size.size := by
      linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)]
    have cube := le_self_pow₀ base (n:=3) (by decide)
    have bound : (m:ℝ)≤10+N.size.size := by linarith only [cast]
    exact ((le_max_right 1 (exponent+6)).trans hm).trans (bound.trans cube)
  have smaller : (D N)^(exponent-IntegerInputScales.B N)≤(D N)^(-6:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le geo.1 (by linarith only [rate])
  have fee : P.prob (fun z=>scarce (mask z))≤1/2 := by
    calc
      _ ≤ 128*(N.size:ℝ)*harmonicBudget P mask := sparse odd Ω P mask
      _ ≤ 128*(N.size:ℝ)*(C*(D N)^(-6:ℝ)) :=
        mul_le_mul_of_nonneg_left (charged.trans (mul_le_mul_of_nonneg_left smaller nonnegative)) (by positivity)
      _ ≤ 128*(3*(D N)^2)*(C*(D N)^(-6:ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left width (by norm_num)) (by positivity)
      _ = 384*C*(D N)^(-4:ℝ) := by
        rw [show (D N)^2=(D N)^(2:ℝ) from (Real.rpow_natCast _ 2).symm]
        rw [show 128*(3*(D N)^(2:ℝ))*(C*(D N)^(-6:ℝ))=
          384*C*((D N)^(2:ℝ)*(D N)^(-6:ℝ)) by ring,←Real.rpow_add dp]
        norm_num
      _ ≤ 384*C*(D N)^(-1:ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le geo.1 (by norm_num)) (by positivity)
      _ ≤ 1/2 := by
        rw [Real.rpow_neg_one,←div_eq_mul_inv]
        exact (div_le_iff₀ dp).mpr (by linarith only [large])
  have complement : P.prob (fun z=>¬scarce (mask z))=1-P.prob (fun z=>scarce (mask z)) := by
    rw [Law.prob,Law.prob,←P.mean_const 1,←P.mean_sub]
    apply P.congr
    intro z _
    by_cases hit : scarce (mask z) <;> simp [hit,P.mean_const]
  rw [complement]
  linarith only [fee]

theorem reached_array_clean (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)< B) (zp : (0:ℝ)< ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
        ∀ {k : ℕ} (hK : cap (u*v)≤2^k) (Ω : Type*) (P : Law Ω) (mask : Ω→Mask (u*v)),
        (1/2:ℝ) ≤ P.prob (fun z=>¬scarce (mask z)) →
        (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N)) ≤
          P.mean (fun z => physicalEventMass hK (hit B ζ (mask z))) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [half_array bp zp,Wave3GPrivateTenArray64.array rh cg bp zp]
    with N half arrays
  intro odd rough u v hu hv eq k hK Ω P mask clean_mass
  subst N
  let n := u*v
  let m : ℝ := (1/2)*exp (-((ζ:ℝ)/32*H n))
  have pointwise (z : Ω) (clean : ¬scarce (mask z)) : m≤physicalEventMass hK (hit B ζ (mask z)) := by
    let S := represented (mask z)
    have sparse := fun i => le_of_not_gt (fun bad => clean ⟨i,bad⟩)
    obtain ⟨gen,room⟩ := arrays odd rough u v rfl hK (mask z) sparse
    let Q := fun (I : Classes u v) (t : Fin (raw n B ζ)→Classes u v) =>
      GoodShared S I ∧ enoughRows B ζ S I t ∧ visitRoom B ζ I t
    have each (I : Classes u v) (g : GoodShared S I) : (1:ℝ)/2≤physicalEventMass hK (Q I) := by
      have h := half.trans (room I g)
      change _≤physicalEventMass hK (fun t => GoodShared S I ∧ enoughRows B ζ S I t ∧ visitRoom B ζ I t)
      simp only [g,true_and]
      exact h
    have all := original_good hK (GoodShared S) Q (1/2) each
    have many : m≤(1/2)*singleMass hK (GoodShared S) := mul_le_mul_of_nonneg_left gen (by norm_num)
    exact many.trans all
  have mp : 0 ≤ m := by dsimp only [m]; positivity
  have scale : (1/4:ℝ)*exp (-((ζ:ℝ)/32*H n))=(1/2:ℝ)*m := by unfold m; ring
  rw [scale]
  refine (mul_le_mul_of_nonneg_right clean_mass mp).trans ?_
  rw [mul_comm,Law.prob,←P.mean_scale]
  apply P.mono
  intro z _
  by_cases clean : ¬scarce (mask z)
  · simpa only [ite_eq_left clean,mul_one] using pointwise z clean
  · simp only [ite_eq_right clean,mul_zero]
    exact mass_nonneg hK _

end ReachedTenArrayCleanCm

#print axioms ReachedTenArrayCleanCm.reached_array_clean
#print axioms ReachedTenArrayCleanCm.clean_of_erasure
