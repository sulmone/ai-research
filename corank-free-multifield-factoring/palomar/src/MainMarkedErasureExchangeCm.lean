/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLateTotalErasureCm
public import MainMarkedLateParentPaymentCm

@[expose] public section

/-! Exchange the realised parent-first erasure sum with the finite
child-first complete-band load on the very same tape. -/
noncomputable section
namespace MainMarkedErasureExchangeCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedOctaveNormalizationCm (weight)
open MainMarkedPhysicalErasureCm (raw)
open MainParentChildIncidences (carrier tapeForm)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7800000

def badNat {B : ℚ} {N e' : ℕ}
    (bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop)
    (Q r : ℕ) (xs : List (Option ℤ)) (q : ℕ) (s : ZMod q) : Prop :=
  if h : q∈children B N e' then bad ⟨q,h⟩ Q r s xs else False

private theorem residueSum (q : ℕ) [NeZero q] (g : ZMod q→ℝ) :
    (∑ t∈range q,g (t:ZMod q))=∑s : ZMod q,g s := by
  refine sum_bij (s:=range q) (t:=univ) (f:=fun t=>g (t:ZMod q)) (g:=g)
    (fun t _=>(t:ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _
    exact mem_univ _
  · intro a ha b hb eq
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ha),ZMod.val_natCast_of_lt (mem_range.mp hb)]
      using congrArg ZMod.val eq
  · intro s _
    exact ⟨s.val,mem_range.mpr (ZMod.val_lt s),ZMod.natCast_zmod_val s⟩
  · intros
    rfl

private theorem move {ι α : Type} {β : α→Type} [Fintype α]
    (S : Finset ι) (T : ∀ a,Finset (β a)) (g : ι→(a : α)→β a→ℝ) :
    (∑i∈S,∑a,∑b∈T a,g i a b)=∑a,∑b∈T a,∑i∈S,g i a b := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

theorem raw_eq {N n : ℕ} (B : ℚ) (e e' : ℕ) (J : Finset ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop) (z : PhysicalRootedLaw.Tape) :
    let Q := z.1.1
    let r := z.1.2
    let xs := z.2
    (∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,if marked Q r (f Q r) (t:ZMod p) xs then
      weight N e e' B p * MainMarkedLateParentPaymentCm.loss B N e e' Q r (f Q r) (t:ZMod p) xs (badNat bad Q r xs)
      else 0) =
      ∑q : Key B N e',∑s : ZMod q.val,raw B N e e' J f (bad q) z s := by
  intro Q r xs
  let qSet := children B N e'
  let F := tapeForm Q r (f Q r) xs
  let S := carrier (rationalCutoff N) (fieldHeight N) (width N B e) Q r
  let I := fun p t q s => (FieldIncidences.X F S (2^e') p t q s:ℝ)
  let U := fun (p t : ℕ) (q : Key B N e') (s : ZMod q.val)=>
    if marked Q r (f Q r) (t:ZMod p) xs ∧ bad q Q r s xs then weight N e e' B p * I p t q.val s.val else 0
  have expand (p t : ℕ) (th : t<p) :
      MainMarkedLateParentPaymentCm.loss B N e e' Q r (f Q r) (t:ZMod p) xs (badNat bad Q r xs)=
      ∑q : Key B N e',∑s : ZMod q.val,if bad q Q r s xs then I p t q.val s.val else 0 := by
    unfold MainMarkedLateParentPaymentCm.loss
    change (∑q∈qSet,∑s∈range q,if badNat bad Q r xs q (s:ZMod q) then I p (t:ZMod p).val q s else 0)=_
    rw [ZMod.val_natCast_of_lt th,show (univ : Finset (Key B N e'))=qSet.attach from univ_eq_attach qSet]
    rw [←sum_attach qSet (fun q => ∑s∈range q,if badNat bad Q r xs q (s:ZMod q) then I p t q s else 0)]
    apply sum_congr rfl
    intro q _
    rw [←residueSum q.val]
    apply sum_congr rfl
    intro s hs
    rw [ZMod.val_natCast_of_lt (mem_range.mp hs)]
    rw [badNat,dite_eq_left q.property]
  calc
    _ = ∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,∑q : Key B N e',∑s : ZMod q.val,U p t q s := by
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro t ht
      rw [expand p t (mem_range.mp ht)]
      by_cases m : marked Q r (f Q r) (t:ZMod p) xs
      · simp only [U,m,true_and,ite_true,mul_sum,mul_ite,mul_zero]
      · simp only [U,m,false_and,ite_false,sum_const_zero]
    _ = ∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑q : Key B N e',∑s : ZMod q.val,∑t∈range p,U p t q s :=
      sum_congr rfl (fun _ _=>sum_congr rfl (fun p _=>move (range p) (fun q : Key B N e'=>(univ : Finset (ZMod q.val))) (U p)))
    _ = ∑k∈J,∑q : Key B N e',∑s : ZMod q.val,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,U p t q s :=
      sum_congr rfl (fun k _=>move (CompleteBandMoment.band (2^k))
        (fun q : Key B N e'=>(univ : Finset (ZMod q.val))) (fun p q s=>∑t∈range p,U p t q s))
    _ = ∑q : Key B N e',∑s : ZMod q.val,∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,U p t q s :=
      move J (fun q : Key B N e'=>(univ : Finset (ZMod q.val))) (fun k q s=>∑p∈CompleteBandMoment.band (2^k),∑t∈range p,U p t q s)
    _ = _ := rfl

end MainMarkedErasureExchangeCm

#print axioms MainMarkedErasureExchangeCm.raw_eq
