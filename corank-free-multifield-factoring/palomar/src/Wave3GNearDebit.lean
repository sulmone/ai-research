/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkBudget

@[expose] public section

noncomputable section
namespace Wave3GNearDebit

open Real Finset FiniteExpectation StrongConcentration
open scoped Classical
set_option maxHeartbeats 2000000

/-- Compare the largest actual per-site reference with the mean over
the same retained rational sites. -/
theorem reference_cap {α : Type*} (P : Finset α) (d : α→ℝ) (K : ℝ)
    (ne : P.Nonempty) (d0 : ∀i∈P,0≤d i) (uniform : ∀i∈P,∀j∈P,d i≤K*d j) :
    ∃C : ℝ,0≤C ∧ (∀i∈P,d i≤C) ∧ C*(P.card:ℝ)≤K*(∑i∈P,d i) := by
  let J := P.image d
  let C := J.max' (ne.image _)
  have cm : C∈J := J.max'_mem _
  obtain ⟨i,ip,ie⟩ := mem_image.mp cm
  have C0 : 0≤C := ie ▸ d0 i ip
  refine ⟨C,C0,(fun j hj => J.le_max' _ (mem_image_of_mem _ hj)),?_⟩
  rw [mul_sum,←nsmul_eq_mul',←Finset.sum_const]
  exact sum_le_sum fun j hj => by rw [←ie];exact uniform i ip j hj

/-- Sum the near-pair positive moment at the actual per-site
references. The near row count enters only once. -/
theorem aggregate {α Ω : Type*} [DecidableEq α] (p : Law Ω) (P : Finset α)
    (thin : α→Finset α) (d : α→ℝ) (f : α→Ω→ℝ)
    (J K C T A ξ : ℝ) (Jp : 0<J) (C0 : 0≤C) (T0 : 0≤T) (A0 : 0≤A) (ξ0 : 0≤ξ)
    (ne : P.Nonempty) (d0 : ∀i∈P,0≤d i ∧ d i≤C)
    (refCap : C*(P.card:ℝ)≤K*(∑i∈P,d i))
    (count : (thinCount P thin:ℝ)≤T*((P.card:ℝ)^2/J+(P.card:ℝ)))
    (moments : ∀i∈P,∀j∈P,i≠j → j∈thin i → p.mean (fun ω => f i ω*f j ω)≤A*(d i*d j)+ξ) :
    (∑i∈P,∑j∈P.filter (fun j => j≠i ∧ j∈thin i),p.mean (fun ω => f i ω*f j ω))+
      4*C^2*thinCount P thin≤
        (A+4)*T*K^2*(∑i∈P,d i)^2*(1/J+1/P.card)+ξ*(P.card:ℝ)^2 := by
  let m := ∑i∈P,d i
  let N := (P.card:ℝ)
  let E := A*C^2+ξ
  have Np : 0<N := Nat.cast_pos.mpr ne.card_pos
  have N0 := Np.le
  have E0 : 0≤E := add_nonneg (mul_nonneg A0 (sq_nonneg _)) ξ0
  have nc : ∑i∈P,((P.filter fun j => j≠i ∧ j∈thin i).card:ℝ)≤thinCount P thin := by
    unfold thinCount
    rw [Nat.cast_sum]
    exact sum_le_sum fun i _ => Nat.cast_le.mpr (card_le_card (by
      intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.2⟩))
  have bound : (∑i∈P,∑j∈P.filter (fun j => j≠i ∧ j∈thin i),p.mean (fun ω => f i ω*f j ω))≤
      E*thinCount P thin := by
    have term (i : α) (hi : i∈P) (j : α) (hj : j∈P.filter (fun j => j≠i ∧ j∈thin i)) :
        p.mean (fun ω => f i ω*f j ω)≤E := by
      obtain ⟨jP,jNe,jThin⟩ := mem_filter.mp hj
      have v : d i*d j≤C^2 := by
        rw [pow_two]
        exact mul_le_mul (d0 i hi).2 (d0 j jP).2 (d0 j jP).1 C0
      exact (moments i hi j jP jNe.symm jThin).trans
        (add_le_add (mul_le_mul_of_nonneg_left v A0) le_rfl)
    have both := sum_le_sum (fun i hi => sum_le_sum (fun j hj => term i hi j hj))
    simp only [sum_const,nsmul_eq_mul] at both
    have eq : (∑i∈P,((P.filter fun j => j≠i ∧ j∈thin i).card:ℝ)*E)=
        E*∑i∈P,((P.filter fun j => j≠i ∧ j∈thin i).card:ℝ) := by
      rw [←sum_mul,mul_comm E]
    rw [eq] at both
    exact both.trans (mul_le_mul_of_nonneg_left nc E0)
  have fullCount : (thinCount P thin:ℝ)≤N^2 := by
    unfold thinCount N
    rw [Nat.cast_sum,pow_two,←nsmul_eq_mul',←Finset.sum_const]
    exact sum_le_sum fun i _ => Nat.cast_le.mpr (card_filter_le _ _)
  have z := mul_le_mul_of_nonneg_left fullCount ξ0
  have cc : (C*N)^2≤(K*m)^2 := pow_le_pow_left₀ (mul_nonneg C0 N0) refCap _
  have fct : (A+4)*C^2*(thinCount P thin:ℝ)≤
      (A+4)*T*K^2*m^2*(1/J+1/N) := by
    have AA : 0≤A+4 := by linarith only [A0]
    apply (mul_le_mul_of_nonneg_left count (show 0≤(A+4)*C^2 by positivity)).trans
    have part : 0≤(A+4)*T*(1/J+1/N) := by positivity
    calc
      _ = ((A+4)*T*(1/J+1/N))*((C*N)^2) := by field_simp [Np.ne',Jp.ne'];ring
      _ ≤ ((A+4)*T*(1/J+1/N))*((K*m)^2) := mul_le_mul_of_nonneg_left cc part
      _ = _ := by ring
  change _≤(A+4)*T*K^2*m^2*(1/J+1/N)+ξ*N^2
  dsimp only [E] at bound
  linarith only [bound,fct,z,
    show (A*C^2+ξ)*(thinCount P thin:ℝ)+4*C^2*thinCount P thin=
      (A+4)*C^2*thinCount P thin+ξ*thinCount P thin by ring]

end Wave3GNearDebit

#print axioms Wave3GNearDebit.aggregate
