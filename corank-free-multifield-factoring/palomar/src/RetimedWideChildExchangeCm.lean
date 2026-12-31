/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LateAuxiliaryParentExchange
import all LateAuxiliaryParentExchange

@[expose] public section

/-! Reindex the lost ordinary hits by the reached child root, with the
same decoded coefficient word and the independently chosen rational cutoff. -/
noncomputable section
namespace RetimedWideChildExchangeCm

open Finset Real FifthIncoming FifthIncomingPublic
open FieldIncidences (Point)
open MainParentChildIncidences (tapeForm)
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000

abbrev ChildTest := ∀ q : ℕ, ZMod q → Prop

def incidence {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (S : Finset Point) (Y l a q b : ℕ) : ℝ :=
  (FieldIncidences.X (tapeForm Q r f xs) S Y l a q b:ℝ)

def loss {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ))
    (S : Finset Point) (Y l a : ℕ) (children : Finset ℕ) (bad : ChildTest) : ℝ :=
  ∑ q∈children,∑ b∈range q,if bad q (b:ZMod q) then incidence (Q:=Q) (r:=r) f xs S Y l a q b else 0

private theorem marked_of_pos {N n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (S : Finset Point) (Y l a q b : ℕ) (prime : q.Prime)
    (len : xs.length=n+2)
    (full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (coprime : Q.Coprime q) (rough : ¬q∣N)
    (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (inside : b∈range q) (positive : 0 < incidence (Q:=Q) (r:=r) f xs S Y l a q b) :
    marked Q r f (b:ZMod q) xs := by
  let _ : Fact q.Prime := ⟨prime⟩
  let _ : NeZero q := ⟨prime.ne_zero⟩
  have hit : 0<FieldIncidences.X (tapeForm Q r f xs) S Y l a q (b:ZMod q).val := by
    rw [ZMod.val_natCast_of_lt (mem_range.mp inside)]
    exact Nat.cast_pos.mp positive
  exact AuxiliaryActualIncidence.completeChild f S Y a (b:ZMod q) xs len full coprime rough anchor hit

theorem source {N n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (S : Finset Point) (Y : ℕ) (children : Finset ℕ)
    (bad : ChildTest) (w : ℝ) (len : xs.length=n+2)
    (full : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs))
    (primes : ∀ q∈children,q.Prime) (coprime : ∀ q∈children,Q.Coprime q)
    (rough : ∀ q∈children,¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ)) :
    w*loss (Q:=Q) (r:=r) f xs S Y 1 0 children bad =
      ∑q∈children,∑b∈range q,if marked Q r f (b:ZMod q) xs then
        if bad q (b:ZMod q) then w*incidence (Q:=Q) (r:=r) f xs S Y 1 0 q b else 0
      else 0 := by
  unfold loss
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  by_cases child : marked Q r f (b:ZMod q) xs
  · rw [ite_eq_left child,mul_ite,mul_zero]
  · have zero : incidence (Q:=Q) (r:=r) f xs S Y 1 0 q b=0 := by
      apply le_antisymm _ (Nat.cast_nonneg _)
      exact le_of_not_gt (fun pos=>child
        (marked_of_pos f xs S Y 1 0 q b (primes q hq) len full (coprime q hq) (rough q hq) anchor hb pos))
    rw [ite_eq_right child,zero,ite_self,mul_zero]

private theorem swap (P C : Finset ℕ) (F : ℕ→ℕ→ℕ→ℕ→ℝ) :
    (∑l∈P,∑a∈range l,∑q∈C,∑b∈range q,F l a q b) =
      ∑q∈C,∑b∈range q,∑l∈P,∑a∈range l,F l a q b := by
  calc
    _ = ∑l∈P,∑q∈C,∑b∈range q,∑a∈range l,F l a q b := by
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
      exact sum_congr rfl (fun _ _=>sum_comm)
    _ = ∑q∈C,∑l∈P,∑b∈range q,∑a∈range l,F l a q b := sum_comm
    _ = _ := sum_congr rfl (fun _ _=>sum_comm)

theorem internal {N n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) (S : Finset Point) (Y : ℕ) (parents children : Finset ℕ)
    (bad : ChildTest) (w : ℕ→ℝ) (w0 : ∀l∈parents,0≤w l) (len : xs.length=n+2)
    (primes : ∀ q∈children,q.Prime) (coprime : ∀ q∈children,Q.Coprime q)
    (rough : ∀ q∈children,¬q∣N) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ)) :
    (∑l∈parents,∑a∈range l,if marked Q r f (a:ZMod l) xs then
      w l*loss (Q:=Q) (r:=r) f xs S Y l a children bad else 0)≤
    ∑q∈children,∑b∈range q,if marked Q r f (b:ZMod q) xs then
      if bad q (b:ZMod q) then ∑l∈parents,∑a∈range l,w l*incidence (Q:=Q) (r:=r) f xs S Y l a q b
      else 0 else 0 := by
  let F := fun (l a q b : ℕ) => if marked Q r f (a:ZMod l) xs then if bad q (b:ZMod q) then
      w l*incidence (Q:=Q) (r:=r) f xs S Y l a q b else 0 else 0
  have expand (l a : ℕ) :
      (if marked Q r f (a:ZMod l) xs then w l*loss (Q:=Q) (r:=r) f xs S Y l a children bad else 0)=
      ∑q∈children,∑b∈range q,F l a q b := by
    by_cases parent : marked Q r f (a:ZMod l) xs
    · simp only [ite_eq_left parent,loss,mul_sum,F,mul_ite,mul_zero]
    · simp only [ite_eq_right parent,F,sum_const_zero]
  simp_rw [expand]
  rw [swap]
  apply sum_le_sum
  intro q hq
  apply sum_le_sum
  intro b hb
  by_cases child : marked Q r f (b:ZMod q) xs
  · rw [ite_eq_left child]
    by_cases failed : bad q (b:ZMod q)
    · rw [ite_eq_left failed]
      apply sum_le_sum
      intro l hl
      apply sum_le_sum
      intro a _
      by_cases parent : marked Q r f (a:ZMod l) xs
      · simp only [F,ite_eq_left parent,ite_eq_left failed,le_refl]
      · simpa only [F,ite_eq_right parent,incidence] using
          mul_nonneg (w0 l hl) (Nat.cast_nonneg (α:=ℝ)
            (FieldIncidences.X (tapeForm Q r f xs) S Y l a q b))
    · simp only [F,ite_eq_right failed,ite_self,sum_const_zero,le_refl]
  · rw [ite_eq_right child]
    apply sum_nonpos
    intro l _
    apply sum_nonpos
    intro a _
    by_cases parent : marked Q r f (a:ZMod l) xs
    · have full := ((FifthIncomingDebit.markSupport f (a:ZMod l) parent.1 len).mp parent).1
      have zero : incidence (Q:=Q) (r:=r) f xs S Y l a q b=0 := by
        apply le_antisymm _ (Nat.cast_nonneg _)
        exact le_of_not_gt (fun pos=>child
          (marked_of_pos f xs S Y l a q b (primes q hq) len full (coprime q hq) (rough q hq) anchor hb pos))
      simp only [F,ite_eq_left parent,zero,mul_zero,ite_self,le_refl]
    · simp only [F,ite_eq_right parent,le_refl]

end RetimedWideChildExchangeCm

#print axioms RetimedWideChildExchangeCm.source
#print axioms RetimedWideChildExchangeCm.internal
