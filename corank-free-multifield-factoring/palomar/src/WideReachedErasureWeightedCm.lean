/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedErasureLawCm

@[expose] public section

/-! Multiple requested keys can share one resident wide field. Charge
lost rows by the actual rational-key occurrences. This gives a
retained-count bound using marginal debits and no independence. -/
noncomputable section
namespace WideReachedErasureWeightedCm

open BitTape BitXCode
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateCompletionMaskCm (Certificate covered)
open ReachedProductMeanDraft (avg)
open scoped Classical

set_option maxRecDepth 27000
set_option maxHeartbeats 2900000

def misses (cs : List Certificate) (p : ℕ) : ℕ := if covered cs p then 0 else 1

def debt (cs : List Certificate) (ks : List ℕ) := (ks.map (misses cs)).sum

private theorem debt_app (cs : List Certificate) (xs ys : List ℕ) :
    debt cs (xs++ys)=debt cs xs+debt cs ys := by
  simp only [debt,List.map_append,List.sum_append]

private theorem debt_pos (cs : List Certificate) (ks : List ℕ) (missing : ks.all (covered cs)=false) :
    1≤debt cs ks := by
  induction ks with
  | nil => simp at missing
  | cons k ks ih =>
    cases h : covered cs k
    · simp only [debt,misses,List.map_cons,List.sum_cons,h,Bool.false_eq_true,ite_false]
      omega
    · simp only [List.all_cons,h,Bool.true_and] at missing
      have tail := ih missing
      simp only [debt,misses,List.map_cons,List.sum_cons,h,ite_true,zero_add] at tail ⊢
      exact tail

theorem counts {N : ℕ} (main : List (Record N)) (cs : List Certificate) (lo hi : ℕ) :
    (MainOutcomeBitsCm.flags main).count true≤
      (SuccessfulDescendantMaskCm.mask main cs lo hi).count true+debt cs (requests lo hi main).flatten := by
  induction main with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    let ks := PrivateDescendantTagsCm.keys lo hi r.2
    let mark := MainOutcomeBitsCm.successful r.2
    let allow := ks.all (covered cs)
    change (mark::MainOutcomeBitsCm.flags rs).count true≤
      ((mark&&allow)::SuccessfulDescendantMaskCm.mask rs cs lo hi).count true+
        debt cs (ks++(requests lo hi rs).flatten)
    rw [debt_app]
    cases h : allow with
    | false =>
      have active := debt_pos cs ks h
      cases mark <;> simp <;> omega
    | true =>
      cases mark <;> simp <;> omega

theorem avg_debt {Ω : Type} [Fintype Ω] (cs : Ω→List Certificate) (ks : List ℕ) :
    avg (fun b=>(debt (cs b) ks:ℝ)) =
      (ks.map (fun p=>avg fun b : Ω=>(misses (cs b) p:ℝ))).sum := by
  induction ks with
  | nil => simp [debt,avg]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    unfold avg
    simp only [debt,List.map_cons,List.sum_cons,Nat.cast_add,Finset.sum_add_distrib,add_div]

theorem deficit {N : ℕ} {Ω : Type} [Fintype Ω] (main : List (Record N)) (lo hi : ℕ)
    (cs : Ω→List Certificate) (factor : Ω→Prop) (q : ℕ) (positive : 0<q) :
    avg (fun b : Ω=>if
      (SuccessfulDescendantMaskCm.mask main (cs b) lo hi).count true+q≤(MainOutcomeBitsCm.flags main).count true ∧
        ¬factor b then (1:ℝ) else 0)≤
      (requests lo hi main).flatten.foldr
        (fun p k=>avg (fun b : Ω=>(misses (cs b) p:ℝ))+k) 0 / q := by
  let ks := (requests lo hi main).flatten
  have fold : ks.foldr (fun p k=>avg (fun b : Ω=>(misses (cs b) p:ℝ))+k) 0=
      (ks.map (fun p=>avg fun b : Ω=>(misses (cs b) p:ℝ))).sum := by
    induction ks with
    | nil => rfl
    | cons p ps ih => simp only [List.foldr_cons,List.map_cons,List.sum_cons,ih]
  change _ ≤ ks.foldr _ _ / _
  rw [fold,←avg_debt]
  have pointwise (b : Ω) :
    (if (SuccessfulDescendantMaskCm.mask main (cs b) lo hi).count true+q≤
       (MainOutcomeBitsCm.flags main).count true ∧ ¬factor b then (1:ℝ) else 0) * (q:ℝ)≤
      (debt (cs b) ks:ℝ) := by
    split
    · rename_i bad
      have raw := counts main (cs b) lo hi
      have enough : q≤debt (cs b) ks := by
        unfold ks
        omega
      simpa only [one_mul] using (Nat.cast_le.mpr enough)
    · simp only [zero_mul]
      exact Nat.cast_nonneg _
  apply (le_div_iff₀ (Nat.cast_pos.mpr positive)).mpr
  unfold avg
  rw [div_mul_eq_mul_div,Finset.sum_mul]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun b _=>pointwise b)) (Nat.cast_nonneg _)

theorem deficit_rate {N : ℕ} {Ω : Type} [Fintype Ω] (main : List (Record N)) (lo hi : ℕ)
    (cs : Ω→List Certificate) (factor : Ω→Prop) (q : ℕ) (positive : 0<q) (δ : ℝ)
    (marginal : ∀ p∈(requests lo hi main).flatten,avg (fun b : Ω=>(misses (cs b) p:ℝ))≤δ) :
    avg (fun b : Ω=>if
      (SuccessfulDescendantMaskCm.mask main (cs b) lo hi).count true+q≤(MainOutcomeBitsCm.flags main).count true ∧
        ¬factor b then (1:ℝ) else 0)≤((requests lo hi main).flatten.length:ℝ)*δ/q := by
  apply (deficit main lo hi cs factor q positive).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  generalize eq : (requests lo hi main).flatten=ks at marginal ⊢
  clear eq
  induction ks with
  | nil => simp
  | cons p ps ih =>
    have head := marginal p List.mem_cons_self
    have tail := ih (fun k hk=>marginal k (List.mem_cons_of_mem _ hk))
    rw [List.foldr_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    linarith only [head,tail]

end WideReachedErasureWeightedCm

#print axioms WideReachedErasureWeightedCm.deficit

#print axioms WideReachedErasureWeightedCm.deficit_rate
