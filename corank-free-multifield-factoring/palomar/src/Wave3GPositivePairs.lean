/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3FCleanWitness
public import CoppersmithUnaryPeeling

@[expose] public section

namespace Wave3GPositivePairs

open FiniteExpectation OriginalFieldLaw StrongConcentration
open CoppersmithUnaryPeeling Filter Real
open scoped Classical Topology

/-- A positive off-diagonal estimate and the source height inequality
suffice for the one-field rate once the clean first moment is priced.
The diagonal cost is accounted for separately. -/
theorem clean_source_rate {I F : Type*} [DecidableEq I]
    (p : Law F) (points : Finset I) (hit : I → F → ℝ) (clean : F → ℝ)
    (L P μ margin ε H : ℝ) (marginPos : 0 < margin) (muRoom : margin ≤ μ)
    (small : ε ≤ margin/16) (timeNonneg : 0 ≤ H) (timeRoom : log 8 ≤ (margin/4)*H)
    (rate : L + margin ≤ P+μ)
    (count : exp ((P-ε)*H) ≤ (points.card : ℝ))
    (bounded : ∀ i ∈ points, ∀ f ∈ p.support, 0 ≤ hit i f ∧ hit i f ≤ 1)
    (lower : ∀ i ∈ points, exp (-(L+ε)*H) ≤ p.mean (hit i))
    (upper : ∀ i ∈ points, p.mean (hit i) ≤ exp (-(L-ε)*H))
    (pair : ∀ i ∈ points, ∀ j ∈ points, i ≠ j →
      p.mean (fun f => hit i f * hit j f) ≤ exp (-(2*L-ε)*H))
    (cleanNonneg : ∀ f ∈ p.support, 0 ≤ clean f)
    (cleanLe : ∀ f ∈ p.support, clean f ≤ total points hit f)
    (loss : p.mean (fun f => total points hit f - clean f) ≤ p.mean (total points hit)/2) :
    exp (-((μ-margin/2)*H)) ≤ p.prob (fun f => 0 < clean f) := by
  let low := exp (-(L+ε)*H)
  let u := exp (-(L-ε)*H)
  let v := exp (-(2*L-ε)*H)
  let m := (points.card : ℝ)
  let Z := total points hit
  let K := exp ((μ-3*margin/4)*H)
  have mPos : 0 < m := (exp_pos _).trans_le count
  have lowPos : 0 < low := exp_pos _
  have Kpos : 0 < K := exp_pos _
  have first : m*low ≤ p.mean Z := by
    change _ ≤ p.mean (fun f => ∑ i ∈ points, hit i f)
    rw [p.mean_sum]
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum lower)
  have meanPos := (mul_pos mPos lowPos).trans_le first
  have diag : u ≤ K*m*low^2 := by
    calc
      _ ≤ K*exp ((P-ε)*H)*low^2 := by
        dsimp only [u,K,low]
        rw [←exp_nat_mul, ←exp_add, ←exp_add]
        apply exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (show L-P+4*ε ≤ μ-3*margin/4 by
          linarith only [small, rate]) timeNonneg
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count Kpos.le) (sq_nonneg _)
  have offDiag : v ≤ K*low^2 := by
    dsimp only [v,K,low]
    rw [←exp_nat_mul, ←exp_add]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show 3*ε ≤ μ-3*margin/4 by
      linarith only [small, muRoom, marginPos]) timeNonneg
    linarith only [h]
  have rawSecond := allPairs p points hit (exp_pos (-(2*L-ε)*H)).le bounded upper pair
  have normalized : p.mean (fun f => (Z f)^2) ≤ (2*K)*(p.mean Z)^2 := by
    apply rawSecond.trans
    change u*m + v*m^2 ≤ _
    calc
      _ ≤ (K*m*low^2)*m + (K*low^2)*m^2 :=
        add_le_add (mul_le_mul_of_nonneg_right diag mPos.le)
          (mul_le_mul_of_nonneg_right offDiag (sq_nonneg _))
      _ = (2*K)*(m*low)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos mPos lowPos).le first 2)
        (by positivity)
  have hitPos := Wave3FCleanWitness.clean_positive p Z clean (2*K) (by positivity)
    cleanNonneg cleanLe meanPos loss normalized
  apply le_trans _ hitPos
  apply (le_div_iff₀ (show 0 < 4*(2*K) by positivity)).mpr
  calc
    _ = 8 * (exp (-((μ-margin/2)*H))*exp ((μ-3*margin/4)*H)) := by dsimp [K]; ring
    _ = exp (log 8-(margin/4)*H) := by
      rw [←exp_add, exp_sub, exp_log (by norm_num : (0:ℝ)<8)]
      rw [show -((μ-margin/2)*H)+(μ-3*margin/4)*H = -(margin/4*H) by ring,
        exp_neg]
      simp only [div_eq_mul_inv]
    _ ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr timeRoom)

/-- The exact source inequality in the peeling profile gives the
exponent reserve without a separately assumed numerical slack. -/
theorem peeling_clean_source_rate {I F : Type*} [DecidableEq I] {B κ μ margin ε H : ℝ}
    {s : PeelingStepR} (valid : PeelingStepValidAt B κ μ margin s)
    (p : Law F) (points : Finset I) (hit : I → F → ℝ) (clean : F → ℝ)
    (marginPos : 0 < margin) (small : ε ≤ margin/16) (timeNonneg : 0 ≤ H)
    (timeRoom : log 8 ≤ (margin/4)*H)
    (count : exp ((B - 1/(3*κ*s.pLo)-ε)*H) ≤ (points.card : ℝ))
    (bounded : ∀ i ∈ points, ∀ f ∈ p.support, 0 ≤ hit i f ∧ hit i f ≤ 1)
    (cleanNonneg : ∀ f ∈ p.support, 0 ≤ clean f)
    (cleanLe : ∀ f ∈ p.support, clean f ≤ total points hit f)
    (loss : p.mean (fun f => total points hit f - clean f) ≤ p.mean (total points hit)/2) :
    let L := (1/κ + κ*(s.pHi+B)/2)/(3*s.a1)
    (∀ i ∈ points, exp (-(L+ε)*H) ≤ p.mean (hit i)) →
    (∀ i ∈ points, p.mean (hit i) ≤ exp (-(L-ε)*H)) →
    (∀ i ∈ points, ∀ j ∈ points, i ≠ j →
      p.mean (fun f => hit i f * hit j f) ≤ exp (-(2*L-ε)*H)) →
    exp (-((μ-margin/2)*H)) ≤ p.prob (fun f => 0 < clean f) := by
  intro L lower upper pair
  obtain ⟨_, _, _, low, high, _, _, _, _, rate, _, _⟩ := valid
  have muRoom : margin ≤ μ := by linarith only [low, high, marginPos]
  exact clean_source_rate p points hit clean L (B-1/(3*κ*s.pLo)) μ margin ε H
    marginPos muRoom small timeNonneg timeRoom rate count bounded lower upper pair
    cleanNonneg cleanLe loss

end Wave3GPositivePairs

#print axioms Wave3GPositivePairs.clean_source_rate
#print axioms Wave3GPositivePairs.peeling_clean_source_rate
