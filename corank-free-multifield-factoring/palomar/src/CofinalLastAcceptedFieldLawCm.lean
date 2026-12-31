/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxPaidPoolCm

@[expose] public section

/-! A bounded fair pool returns the last accepted field. Its payoff
is bounded by the one-slot payoff divided by one-slot acceptance. -/
noncomputable section
namespace CofinalLastAcceptedFieldLawCm

open FairStoppedSuffix FairStoppedSuffix.Reader
open FreshAuxPaidPoolCm (pool complementary)
open scoped Classical

set_option autoImplicit false

def last {A B : Type} (keep : A→Option B) : List A→Option B
  | [] => none
  | a::rest => (last keep rest).or (keep a)

theorem reverse_head {A B : Type} (keep : A→Option B) (xs : List A) :
    last keep xs=(xs.reverse.filterMap keep).head? := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [last,ih,List.reverse_cons,List.filterMap_append,List.head?_append]
    cases h : keep a <;> simp [h]

private theorem absent {A B : Type} (keep : A→Option B) (xs : List A) :
    last keep xs=none ↔ ∀ a∈xs,keep a=none := by
  induction xs with
  | nil => simp [last]
  | cons a rest ih =>
    rw [List.forall_mem_cons,last]
    cases h : last keep rest with
    | none =>
      change keep a=none ↔ keep a=none ∧ _
      exact ⟨fun h₁=>⟨h₁,ih.mp h⟩,And.left⟩
    | some b =>
      change (some b : Option B)=none ↔ keep a=none ∧ _
      constructor
      · intro bad
        cases bad
      · rintro ⟨_,all⟩
        exact h.symm.trans (ih.mpr all)

private theorem no_hit {A B : Type} (slot : Reader A) (keep : A→Option B) (n : ℕ) :
    (pool slot n).mean (fun xs=>if last keep xs=none then (1:ℝ) else 0)=
      (slot.mean (fun x=>if keep x=none then 1 else 0))^n := by
  let test := fun x=>keep x=none
  have same : (fun xs : List A=>if last keep xs=none then (1:ℝ) else 0) =
      (fun xs=>@ite ℝ (∀ x∈xs,test x)
        (@List.decidableBAll A test (fun a=>Classical.propDecidable (test a)) xs) 1 0) := by
    funext xs
    by_cases empty : last keep xs=none
    · rw [ite_eq_left empty,ite_eq_left ((absent keep xs).mp empty)]
    · rw [ite_eq_right empty,ite_eq_right (fun hit=>empty ((absent keep xs).mpr hit))]
  have single : (fun x : A=>@ite ℝ (test x) (Classical.propDecidable (test x)) 1 0) =
      (fun x=>if keep x=none then (1:ℝ) else 0) := by
    funext x
    by_cases keepEq : keep x=none
    · rw [ite_eq_left keepEq,ite_eq_left keepEq]
    · rw [ite_eq_right keepEq,ite_eq_right keepEq]
  exact (congrArg (pool slot n).mean same).trans
    ((FreshAuxPaidPoolCm.all_bad slot test n).trans (congrArg (fun q : ℝ=>q^n) (congrArg slot.mean single)))

theorem mean_step {A B : Type} (slot : Reader A) (keep : A→Option B) (pay : B→ℝ) (n : ℕ) :
    (pool slot (n+1)).mean (fun xs=>(last keep xs).elim 0 pay)=
      (pool slot n).mean (fun xs=>(last keep xs).elim 0 pay)+
      (slot.mean (fun x=>if keep x=none then (1:ℝ) else 0))^n*
        slot.mean (fun x=>(keep x).elim 0 pay) := by
  have atHead (a : A) (xs : List A) :
      (last keep (a::xs)).elim 0 pay=(last keep xs).elim 0 pay+
        (if last keep xs=none then (1:ℝ) else 0)*(keep a).elim 0 pay := by
    cases h : last keep xs <;> simp [last,h]
  rw [pool,Reader.mean_bind]
  simp only [Reader.mean_bind,Reader.mean]
  simp_rw [atHead,Reader.mean_add,Reader.mean_mul,no_hit]
  rw [Reader.mean_const]
  simp_rw [mul_comm ((slot.mean (fun x=>if keep x=none then (1:ℝ) else 0))^n)]
  rw [Reader.mean_mul]

theorem price {A B : Type} (slot : Reader A) (keep : A→Option B) (pay : B→ℝ) (C : ℝ)
    (slotBound : slot.mean (fun x=>(keep x).elim 0 pay)≤
      C*slot.mean (fun x=>if keep x≠none then (1:ℝ) else 0)) (n : ℕ) :
    (pool slot n).mean (fun xs=>(last keep xs).elim 0 pay)≤
      C*(1-(slot.mean (fun x=>if keep x=none then (1:ℝ) else 0))^n) := by
  let q := slot.mean (fun x=>if keep x=none then (1:ℝ) else 0)
  have q0 : 0≤q := by
    change 0 ≤ slot.mean (fun x=>if keep x=none then (1:ℝ) else 0)
    calc
      0 = slot.mean (fun _ => (0:ℝ)) := (Reader.mean_const slot 0).symm
      _ ≤ _ := RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun x _=>by split <;> norm_num)
  have total : slot.mean (fun x=>if keep x≠none then (1:ℝ) else 0)+q=1 := by
    calc
      _ = slot.mean (fun x=>(if keep x≠none then (1:ℝ) else 0)+(if keep x=none then 1 else 0)) :=
        (Reader.mean_add slot _ _).symm
      _ = slot.mean (fun _ => (1:ℝ)) := by
        apply congrArg slot.mean
        funext x
        by_cases keepEq : keep x=none <;> simp [keepEq]
      _ = 1 := Reader.mean_const slot 1
  have yes : slot.mean (fun x=>if keep x≠none then (1:ℝ) else 0)=1-q := by linarith only [total]
  rw [yes] at slotBound
  change (pool slot n).mean (fun xs=>(last keep xs).elim 0 pay)≤C*(1-q^n)
  induction n with
  | zero => simp [pool,last,Reader.mean]
  | succ n ih =>
    rw [mean_step]
    change _+q^n*slot.mean (fun x=>(keep x).elim 0 pay)≤C*(1-q^(n+1))
    calc
      _ ≤ C*(1-q^n)+q^n*(C*(1-q)) :=
        add_le_add ih (mul_le_mul_of_nonneg_left slotBound (pow_nonneg q0 _))
      _ = _ := by rw [pow_succ]; ring

end CofinalLastAcceptedFieldLawCm

#print axioms CofinalLastAcceptedFieldLawCm.reverse_head
#print axioms CofinalLastAcceptedFieldLawCm.mean_step
#print axioms CofinalLastAcceptedFieldLawCm.price
