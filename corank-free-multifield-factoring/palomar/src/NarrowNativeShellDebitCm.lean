/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowNonemptyShellDebit

@[expose] public section

/-! Exclude sources fully smooth at the exact native lower shell cutoff. -/
noncomputable section
namespace NarrowNativeShellDebitCm

open Real Filter Finset IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling FifthIncoming FifthChildAlgebra
open FiniteExpectation StrongConcentration Wave3GAnchorRetention
open Wave3GPhysicalSourceObs (observe ordinary tags)
open Wave3GOneFieldHit (hitScore)
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

theorem alphabet_mono {κ e f : ℝ} (k : 0 < κ) (le : e ≤ f) (N : ℕ) :
    alphabet κ e N ≤ alphabet κ f N := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  unfold AuxiliaryPrintedScales.bits
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)) k.le)

private theorem ordinary_mono {lo hi : ℕ} (le : lo ≤ hi) (z : Option ℤ) :
    ordinary lo z → ordinary hi z := by
  cases z with
  | none => exact id
  | some x =>
    intro h
    apply Nat.mem_smoothNumbers'.mpr
    intro q prime dvd
    exact (Nat.mem_smoothNumbers'.mp h q prime dvd).trans_le (Nat.succ_le_succ le)

/-- The cofinal plan leaves enough space between its actual lower
cutoff and the intermediate exponent already used for the first moment. -/
theorem scheduled_room {B η lowerRate margin : ℝ} {s : PeelingStepR}
    (positive : 0 < margin) (lifted : eta_copp-3*margin/8 ≤ η)
    (space : lowerRate+η ≤ B-margin/8)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    lowerRate ≤ s.a1-margin/2 := by
  obtain ⟨_,_,_,gap,_,_,_,_,_,_,_,_⟩ := valid
  change B-eta_copp+margin ≤ s.a1 at gap
  linarith only [positive, lifted, space, gap]

/-- Filter the entire analytic tag set to the precise native interval.
Bulk smoothness can still use the smaller analytic cutoff. -/
theorem target_bounds {B lowerRate : ℝ} (above : B-eta_copp ≤ lowerRate) (N upper : ℕ)
    {q : ℕ} (tag : q ∈ NarrowNonemptyShellDebit.shell (alphabet kappa_u lowerRate N) upper) :
    q.Prime ∧ alphabet kappa_u (B-eta_copp) N ≤ q ∧ q ≤ upper := by
  obtain ⟨prime,low,high⟩ := NarrowNonemptyShellDebit.shell_mem.mp tag
  have k : 0 < kappa_u := by linarith only [kappa_u_bounds.1]
  exact ⟨prime,(alphabet_mono k above N).trans low.le,high⟩

/-- The fully lower-smooth first moment costs at most one sixteenth of
the raw source mean at every supported field address. -/
theorem mean (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B margin cap lowerRate : ℝ} {s : PeelingStepR}
    (close : b_copp < B) (Bcap : B ≤ 24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (cap0 : 0 < cap) (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (room : lowerRate ≤ s.a1-margin/2) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0 < N.size) (n y Q r : ℕ) (phase : ZMod 1)
      (points : Finset (ℕ×ℕ)) (c e : ℕ → ℤ),
      let W := (s.pHi+B)/2
      let V := alphabet kappa_u W N
      let M := height kappa_u N
      n+2=ActualFieldDegree.degree kappa_u N →
      Q∈fieldPrimes M → r∈offsets M →
      (∀ v∈points, PointData 1 y M V Q r phase v) →
      2 ≤ points.card →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree kappa_u N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0 < j → j ≤ ActualFieldDegree.degree kappa_u N → |(c j:ℝ)| ≤ (Q:ℝ)/2) →
      (∀ j,0 ≤ e j ∧ e j ≤ 1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      (∀ v∈points, IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v)) →
      let p := SharedRootDrawCm.coefficientLaw N n jp
      let cut := alphabet kappa_u s.a1 N
      let low := alphabet kappa_u lowerRate N
      let raw := total points (hitScore cut Q r f)
      p.mean (total points (hitScore low Q r f)) ≤ p.mean raw/16 := by
  let W := (s.pHi+B)/2
  let mid := s.a1-margin/2
  let ε := min (margin/48) (1/20)
  let L := (1/kappa_u+kappa_u*W)/(3*s.a1)
  let T := (1/kappa_u+kappa_u*W)/(3*mid)
  let C := Stage2PhysicalScales.pointConstant/2
  have C0 : 0 < C := half_pos Stage2PhysicalScales.pointConstant_pos
  have Cp : 0 < C/16 := by positivity
  have ε0 : 0 < ε := lt_min (div_pos mp (by norm_num)) (by norm_num)
  have ε1 : ε ≤ 1/10 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨upp,_⟩ := Wave3GPeelingRanges.peelingFits close Bcap mp.le ε1 incoming valid
  obtain ⟨middle,_,sep⟩ := NarrowNonemptyShellDebit.intermediate close Bcap mp incoming valid
  have κp := zero_lt_one.trans upp.kappaLow
  have gap : L+ε+margin/16 ≤ T-2*ε := by
    have εsm : ε ≤ margin/48 := min_le_left _ _
    change L+margin/6 ≤ T at sep
    linarith only [sep,εsm,mp]
  filter_upwards [
    Wave3GSourceMoments.twoPoint rh grh upp.kappaLow upp.kappaHigh upp.widthLow upp.cutoffLow
      upp.cutoffHigh cap0 upp.box upp.spectral ε0 upp.rate upp.lowerRoom,
    Wave3GSourceMoments.twoPoint rh grh middle.kappaLow middle.kappaHigh middle.widthLow middle.cutoffLow
      middle.cutoffHigh cap0 middle.box middle.spectral ε0 middle.rate middle.lowerRoom,
    timeTop.eventually_ge_atTop 0,timeTop.eventually_ge_atTop (-(log (C/16))/(margin/16))]
    with N upper point H0 time
  intro jp n y Q r phase points c e W' V M degree hQ hr data two anchor digits coeff f units p cut low raw
  have alo : low ≤ alphabet kappa_u mid N := alphabet_mono κp room N
  have paid : -(log (C/16)) ≤ (margin/16)*H N := by
    have h := (div_le_iff₀ (show 0 < margin/16 by positivity)).mp time
    simpa only [mul_comm (H N)] using h
  have price : exp (-((T-2*ε)*H N)) ≤ (C/16)*exp (-((L+ε)*H N)) := by
    rw [←exp_log Cp,←exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right gap H0
    linarith only [h,paid]
  have each (v : ℕ×ℕ) (hv : v∈points) : p.mean (hitScore low Q r f v) ≤ p.mean (hitScore cut Q r f v)/16 := by
    obtain ⟨w₁,w₂,h₁,h₂,ne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < points.card)
    obtain ⟨w,hw,different⟩ : ∃ w∈points,v≠w := by
      by_cases same : v=w₁
      · exact ⟨w₂,h₂,same ▸ ne⟩
      · exact ⟨w₁,h₁,same⟩
    have hi := (point jp n y Q r phase v w c e degree hQ hr (data v hv) (data w hw) different
      anchor digits coeff (units v hv) (units w hw)).2.1
    have lo := (upper jp n y Q r phase v w c e degree hQ hr (data v hv) (data w hw) different
      anchor digits coeff (units v hv) (units w hw)).1
    have mono : p.mean (hitScore low Q r f v) ≤ p.mean (hitScore (alphabet kappa_u mid N) Q r f v) := by
      apply p.mono
      intro xs _
      rw [← Wave3GPhysicalSourceObs.source_bit low f v xs,
        ← Wave3GPhysicalSourceObs.source_bit (alphabet kappa_u mid N) f v xs]
      unfold rawBit
      by_cases h : ordinary low (observe (Q:=Q) (r:=r) f v xs)
      · rw [ite_eq_left h,ite_eq_left (ordinary_mono alo _ h)]
      · rw [ite_eq_right h]
        split <;> norm_num
    refine mono.trans (hi.trans (price.trans ?_))
    have h := div_le_div_of_nonneg_right lo (show 0 ≤ (16:ℝ) by norm_num)
    rw [div_mul_eq_mul_div]
    exact h
  calc
    _ = ∑ v∈points,p.mean (hitScore low Q r f v) := p.mean_sum _ _
    _ ≤ ∑ v∈points,p.mean (hitScore cut Q r f v)/16 := Finset.sum_le_sum each
    _ = p.mean raw/16 := by rw [←Finset.sum_div,←p.mean_sum]; rfl

end NarrowNativeShellDebitCm

#print axioms NarrowNativeShellDebitCm.scheduled_room
#print axioms NarrowNativeShellDebitCm.target_bounds
#print axioms NarrowNativeShellDebitCm.mean
