/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusCensorCm
public import FifthOwnRationalPopulation
import all FifthOwnRationalPopulation

@[expose] public section

/-! Bound the total number of rational survivors across one complete
address window. The cofactor and denominator determine the offset
and numerator when the denominator is smaller than the address prime. -/
noncomputable section
namespace NarrowRationalAverageCm

open Finset FifthIncoming
open scoped Classical BigOperators

set_option maxRecDepth 27000
set_option maxHeartbeats 4900000

def quotient (p Q r : ℕ) (v : ℕ×ℕ) := (r*v.2-Q*v.1)/p

def carrier (A : Finset ℕ) (p Q r V : ℕ) : Finset (ℕ×ℕ) :=
  ((range V) ×ˢ Ioc 0 V).filter fun v =>
    quotient p Q r v ∈ A ∧ Q*v.1+p*quotient p Q r v=r*v.2

theorem unique {p Q r s a c b k : ℕ} (hQ : Q.Prime) (bp : 0<b) (bQ : b<Q)
    (rQ : r<Q) (sQ : s<Q) (one : Q*a+p*k=r*b) (two : Q*c+p*k=s*b) :
    r=s ∧ a=c := by
  let _ : Fact Q.Prime := ⟨hQ⟩
  have bh : (b:ZMod Q)≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d=>(not_le_of_gt bQ) (Nat.le_of_dvd bp d)
  have left := congrArg (fun x : ℕ=>(x:ZMod Q)) one
  have right := congrArg (fun x : ℕ=>(x:ZMod Q)) two
  push_cast at left right
  rw [ZMod.natCast_self,zero_mul,zero_add] at left right
  have same : (r:ZMod Q)*(b:ZMod Q)=(s:ZMod Q)*(b:ZMod Q) := left.symm.trans right
  have rs := mul_right_cancel₀ bh same
  have e : r=s := by
    simpa only [ZMod.val_natCast_of_lt rQ,ZMod.val_natCast_of_lt sQ] using congrArg ZMod.val rs
  subst s
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hQ.pos (Nat.add_right_cancel (one.trans two.symm))⟩

theorem total (A : Finset ℕ) (p M Q V : ℕ) (hq : Q∈fieldPrimes M) (width : V<Q) :
    (∑ r∈offsets M,(carrier A p Q r V).card)≤A.card*V := by
  let choices := (offsets M).sigma (fun r=>carrier A p Q r V)
  let index := fun x : (Σ _ : ℕ, ℕ×ℕ) => (quotient p Q x.1 x.2,x.2.2)
  have one (x : (Σ _ : ℕ, ℕ×ℕ)) (mem : x∈choices) : index x∈A ×ˢ Ioc 0 V := by
    have evidence := (mem_filter.mp (mem_sigma.mp mem).2)
    exact mem_product.mpr ⟨evidence.2.1,(mem_product.mp evidence.1).2⟩
  have inj : Set.InjOn index (choices : Set (Σ _ : ℕ, ℕ×ℕ)) := by
    intro ⟨r,a,b⟩ hx ⟨s,c,d⟩ hy equality
    have rd := mem_sigma.mp hx
    have sd := mem_sigma.mp hy
    obtain ⟨broad,ak,ae⟩ := mem_filter.mp rd.2
    obtain ⟨_,ck,ce⟩ := mem_filter.mp sd.2
    have bd : b=d := congrArg Prod.snd equality
    subst d
    have key : quotient p Q r (a,b)=quotient p Q s (c,b) := congrArg Prod.fst equality
    rw [←key] at ce
    have bV := mem_Ioc.mp (mem_product.mp broad).2
    obtain ⟨same,point⟩ := unique (fieldPrimeData hq).1 bV.1 (bV.2.trans_lt width)
      (offsetLt hq rd.1) (offsetLt hq sd.1) ae ce
    change r=s at same
    change a=c at point
    subst s
    subst c
    rfl
  have bound := card_le_card_of_injOn index one inj
  simpa only [choices,card_sigma,card_product,Nat.card_Ioc,Nat.sub_zero] using bound

theorem original_average (A : Finset ℕ) (p M V : ℕ) (room : 0<envSize M)
    (width : ∀ Q∈fieldPrimes M,V<Q) :
    originalMean M (fun Q r=>(carrier A p Q r V).card) ≤
      (A.card:ℝ)*V/(offsets M).card := by
  have bound (Q : ℕ) (hq : Q∈fieldPrimes M) :
      (∑ r∈offsets M,((carrier A p Q r V).card:ℝ)) ≤ (A.card:ℝ)*V := by
    exact_mod_cast total A p M Q V hq (width Q hq)
  have sum := sum_le_sum (s:=fieldPrimes M) bound
  rw [sum_const,nsmul_eq_mul] at sum
  have p0 : (fieldPrimes M).card≠0 := by
    intro zero
    simp [envSize,zero] at room
  have r0 : (offsets M).card≠0 := by
    intro zero
    simp [envSize,zero] at room
  unfold originalMean
  apply (div_le_div_of_nonneg_right sum room.le).trans_eq
  unfold envSize
  field_simp [p0,r0]

end NarrowRationalAverageCm

#print axioms NarrowRationalAverageCm.total
#print axioms NarrowRationalAverageCm.original_average
