/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorCollisions
public import Wave3GCollisionBudget

@[expose] public section

namespace Wave3GSourceLabelDebit

open Finset FieldIncidences Wave3GAncestorCofactor
open scoped Classical
set_option maxHeartbeats 1200000

def height (Q r : ℕ) (v : Point) : ℤ := (r:ℤ)*v.2-(Q:ℤ)*v.1

theorem tag_determinant {p Q r : ℕ} (v w : Point) (cop : IsCoprime (p:ℤ) Q)
    (vh : (p:ℤ)∣height Q r v) (wh : (p:ℤ)∣height Q r w) :
    (p:ℤ)∣determinant v w := by
  obtain ⟨a,b,bez⟩ := cop
  have d : (Q:ℤ)*determinant v w=(w.2:ℤ)*height Q r v-(v.2:ℤ)*height Q r w := by
    unfold determinant height
    ring
  have div : (p:ℤ)∣(Q:ℤ)*determinant v w := by
    rw [d]
    exact dvd_sub (dvd_mul_of_dvd_right vh _) (dvd_mul_of_dvd_right wh _)
  have e : determinant v w=a*((p:ℤ)*determinant v w)+b*((Q:ℤ)*determinant v w) := by
    linear_combination -(determinant v w)*bez
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right div _)

/-- The fixed rational source tag and its activated mark both divide
the same determinant. This gives the source point multiplicity of
each bad slope label used in the clean-loss estimate. -/
theorem label_count {p q Q r A : ℕ} [Fact q.Prime]
    (pp : 0<p) (pQ : IsCoprime (p:ℤ) Q) (pq : IsCoprime (p:ℤ) q)
    (S : Finset Point) (s : ZMod q)
    (sites : ∀w∈S,0<w.2 ∧ w.1.Coprime w.2 ∧ w.1≤A ∧ w.2≤A ∧ A≤2*w.2 ∧ w.2.Coprime q)
    (tag : ∀w∈S,(p:ℤ)∣height Q r w) :
    (S.filter (fun w => FieldIncidences.slope q w=s.val)).card≤3*(2*(A*A/(p*q))+1) := by
  let B := S.filter (fun w => FieldIncidences.slope q w=s.val)
  by_cases ne : B.Nonempty
  · obtain ⟨v,vB⟩ := ne
    obtain ⟨vm,slopeV⟩ := mem_filter.mp vB
    have data := sites v vm
    have bound := Wave3GAncestorCollisions.boundedCollision v S
      (Nat.mul_pos pp (Fact.out : q.Prime).pos) data.1 data.2.1
      ⟨data.2.2.1,data.2.2.2.1⟩ data.2.2.2.2.1
      (fun w h => ⟨(sites w h).2.2.1,(sites w h).2.2.2.1⟩)
    apply le_trans _ bound
    apply card_le_card
    intro w hw
    obtain ⟨wm,slopeW⟩ := mem_filter.mp hw
    have d₁ := tag_determinant v w pQ (tag v vm) (tag w wm)
    have d₂ := mark_divides_determinant v w data.2.2.2.2.2 (sites w wm).2.2.2.2.2
      (slopeW.trans slopeV.symm)
    apply mem_filter.mpr
    refine ⟨wm,?_⟩
    rw [Nat.cast_mul]
    exact pq.mul_dvd d₁ d₂
  · change B.card≤_
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

/-- The two finite grid-bad costs have strict relative exponential room
in the actual one-pass peeling schedule. -/
theorem exponent {B margin : ℝ} {s : CoppersmithUnaryPeeling.PeelingStepR}
    (valid : CoppersmithUnaryPeeling.PeelingStepValidAt B Coppersmith.kappa_u Coppersmith.eta_copp margin s)
    (gap : s.pHi-s.pLo+Coppersmith.eta_copp≤3/10) :
    let b := 1/(3*Coppersmith.kappa_u*s.pLo)
    let W := (s.pHi+B)/2
    let a := B-Coppersmith.eta_copp
    s.a1-(2*B-s.a1-b)-(B-b)≤ -(2/5:ℝ) ∧
      2*W-s.pLo-a+s.a1-(2*B-s.a1-b)-(B-b)≤ -(1/10:ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last⟩ := valid
  intro b W a
  have e : 2/(3*Coppersmith.kappa_u*s.pLo)=2*b := by dsimp only [b];ring
  rw [e] at last
  constructor
  · linarith only [last]
  · dsimp only [W,a]
    linarith only [last,gap]

end Wave3GSourceLabelDebit

#print axioms Wave3GSourceLabelDebit.label_count
#print axioms Wave3GSourceLabelDebit.exponent
