/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenReachedErasure
public import Wave3GPrivateTenArray64
import all MainPrivateJointSign

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenReachedArray64

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenMask (Mask represented)
open Wave3GPrivateTenReachedErasure (harmonicBudget scarce reached_rate)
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

/-- The physical array includes its first, shared genus draw. The
remaining draws are tested against the same reached field's mask. -/
def hit (B ζ : ℚ) (mask : Mask (u*v)) (t : Fin (raw (u*v) B ζ+1)→Classes u v) : Prop :=
  let S := represented mask
  GoodShared S (t 0) ∧ enoughRows B ζ S (t 0) (fun i=>t i.succ) ∧
    visitRoom B ζ (t 0) (fun i=>t i.succ)

private theorem half_array {B ζ : ℚ} (bp : (0:ℝ)< B) (zp : (0:ℝ)< ζ) :
    ∀ᶠ N : ℕ in atTop, (1:ℝ)/2 ≤
      1-(4*exp (-(((B:ℝ)+3*(ζ:ℝ)/16)*H N))+10*exp (-(5*(ζ:ℝ)/32*H N))) := by
  let R : ℝ := (B:ℝ)+3*(ζ:ℝ)/16
  let V : ℝ := 5*(ζ:ℝ)/32
  have rp : 0<R := by dsimp only [R]; positivity
  have vp : 0<V := by dsimp only [V]; positivity
  filter_upwards [timeTop.eventually_ge_atTop (log 16/R),timeTop.eventually_ge_atTop (log 40/V)] with N h r
  have expR : (16:ℝ)≤exp (R*H N) :=
    (log_le_iff_le_exp (by norm_num)).mp (((div_le_iff₀ rp).mp h).trans_eq (mul_comm _ _))
  have expV : (40:ℝ)≤exp (V*H N) :=
    (log_le_iff_le_exp (by norm_num)).mp (((div_le_iff₀ vp).mp r).trans_eq (mul_comm _ _))
  have r1 := one_div_le_one_div_of_le (by norm_num : 0<(16:ℝ)) expR
  have r2 := one_div_le_one_div_of_le (by norm_num : 0<(40:ℝ)) expV
  rw [one_div,←exp_neg] at r1 r2
  dsimp only [R,V] at r1 r2
  linarith only [r1,r2]

/-- A single harmonic erasure estimate on the actual reached field
law yields the concrete first shared class and 64-row success event.
The average is taken over the same field used for every centered
screen and the entire physical class array. -/
theorem reached_array (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)< B) (zp : (0:ℝ)< ζ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
        ∀ {k : ℕ} (hK : cap (u*v)≤2^k) (Ω : Type*) (P : Law Ω) (mask : Ω→Mask (u*v)),
        harmonicBudget P mask≤exp (-(ε*H N)) →
        (1-exp (-((ε/2)*H N)))*((1/2)*exp (-((ζ:ℝ)/32*H N))) ≤
          P.mean (fun z => physicalEventMass hK (hit B ζ (mask z))) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [half_array bp zp,Wave3GPrivateTenArray64.array rh cg bp zp,reached_rate rh cg ep]
    with N half arrays field
  intro odd rough u v hu hv eq k hK Ω P mask budget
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
  have fail := field odd Ω P mask budget
  have clean_mass : 1-exp (-((ε/2)*H n))≤P.prob (fun z => ¬scarce (mask z)) := by
    have e : P.prob (fun z => ¬scarce (mask z))=1-P.prob (fun z => scarce (mask z)) := by
      rw [Law.prob,Law.prob,←P.mean_const 1,←P.mean_sub]
      apply P.congr
      intro z _
      by_cases q : scarce (mask z) <;> simp [q,P.mean_const]
    rw [e]
    linarith only [fail]
  have mp : 0 ≤ m := by dsimp only [m]; positivity
  refine (mul_le_mul_of_nonneg_right clean_mass mp).trans ?_
  rw [mul_comm,Law.prob,←P.mean_scale]
  apply P.mono
  intro z _
  by_cases clean : ¬scarce (mask z)
  · simpa only [ite_eq_left clean,mul_one] using pointwise z clean
  · simp only [ite_eq_right clean,mul_zero]
    exact mass_nonneg hK _

end Wave3GPrivateTenReachedArray64

#print axioms Wave3GPrivateTenReachedArray64.reached_array
