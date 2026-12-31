/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedTreeDebitCm
public import RetimedWideSameFieldRecurrenceCm
public import AuxiliaryRowRecurrence
public import Batteries.Tactic.OpenPrivate
import all AuxiliaryRowRecurrence
import all LateAuxiliarySourceSupply

@[expose] public section

/-! The failure mass of the literal reached wide suffix. Lookup
keeps the previously charged children and adds only the entered row. -/
noncomputable section
namespace WideReachedSuffixDebitCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open AuxiliaryScheduleBounds (intervalPrimes splitPrimes disjointPrimes)
open AuxiliaryRowRecurrence (term termEq)
open AuxiliaryChildDebit (massNonneg)
open AuxiliaryExecutedFrame (Mode)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Good)
open LateAuxiliaryRowDebit (factor seed)
open LateAuxiliarySourceSupply (majorant)
open private price from LateAuxiliarySourceSupply
open scoped Classical BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6900000

abbrev Resident (N : ℕ) := ℕ→ℕ→List (Option ℤ)→Mount N

def status {N : ℕ} (resident : Resident N) (rows : List Frame) :
    AuxiliaryRowRecurrence.State :=
  fun l Q r s xs=>¬Good (resident Q r xs) (.internal l s) (BitTape.Public.lookup l rows)

def rowStatus {N : ℕ} (resident : Resident N) (R : Frame) (rows : List Frame) :
    AuxiliaryRowRecurrence.State :=
  fun l Q r s xs=>¬Good (resident Q r xs) (.internal l s) (R::rows)

def cap (base : ℕ) : List Frame→ℕ
  | [] => base
  | R::_ => R.parent

def Compatible (base : ℕ) : List Frame→Prop
  | [] => True
  | R::rows => base≤R.child ∧ R.child≤R.parent ∧ R.child=cap base rows ∧ Compatible base rows

def total {N n M : ℕ} (base : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (rows : List Frame) : ℝ :=
  ∑ q∈intervalPrimes base (cap base rows),term (M:=M) u f (status resident rows) q

def added {N n M : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (R : Frame) (rows : List Frame) : ℝ :=
  ∑q∈intervalPrimes R.child R.parent,term (M:=M) u f (rowStatus resident R rows) q

theorem carry {N n M : ℕ} (base : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (R : Frame) (rows : List Frame) (valid : Compatible base (R::rows)) :
    total (M:=M) base u f resident (R::rows)=total (M:=M) base u f resident rows+added (M:=M) u f resident R rows := by
  obtain ⟨lower,upper,linked,_⟩ := valid
  unfold total added
  rw [cap,splitPrimes lower upper,sum_union disjointPrimes]
  congr 1
  · rw [←linked]
    apply sum_congr rfl
    intro l hl
    have le := (mem_Ioc.mp (mem_filter.mp hl).1).2
    have same : status resident (R::rows) l=status resident rows l := by
      funext Q r s xs
      simp only [status,BitTape.Public.lookup,ite_eq_left (le.trans upper),ite_eq_left le]
    let _ : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
    rw [termEq,termEq,AuxiliaryChildDebit.childMass,AuxiliaryChildDebit.childMass,same]
  · apply sum_congr rfl
    intro l hl
    obtain ⟨⟨lo,hi⟩,pr⟩ := (mem_filter.mp hl).imp mem_Ioc.mp id
    have same : status resident (R::rows) l=rowStatus resident R rows l := by
      funext Q r s xs
      simp only [status,rowStatus,BitTape.Public.lookup,ite_eq_left hi,ite_eq_right (not_le_of_gt lo)]
    let _ : Fact l.Prime := ⟨pr⟩
    rw [termEq,termEq,AuxiliaryChildDebit.childMass,AuxiliaryChildDebit.childMass,same]

theorem nonnegative {N n M : ℕ} (base : ℕ) (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (resident : Resident N) (rows : List Frame) : 0≤total (M:=M) base u f resident rows := by
  unfold total
  apply sum_nonneg
  intro l hl
  let _ : Fact l.Prime := ⟨(mem_filter.mp hl).2⟩
  rw [termEq]
  exact div_nonneg (massNonneg u f (status resident rows l)) (Nat.cast_nonneg _)

theorem eventual (depth : ℕ) {T : ℝ} (Tp : 0<T) :
    ∀ᶠ N : ℕ in atTop,∀ n M base : ℕ,∀ (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      ∀ (resident : Resident N) (rows : List Frame), Compatible base rows → rows.length=depth+1 →
      (∀ R rs, (R::rs) <:+ rows →
        added (M:=M) u f resident R rs≤factor N*(seed N+sqrt (total (M:=M) base u f resident rs))) →
      total (M:=M) base u f resident rows≤(D N)^(-T) := by
  filter_upwards [price depth Tp,IntegerInputScales.geometry] with N priceAt scale
  intro n M base u f resident rows valid eqLength debit
  have coef : 1≤factor N := one_le_pow₀ (n:=144) scale.1
  have seed0 : 0≤ seed N := rpow_nonneg (zero_le_one.trans scale.1) _
  have bound (xs : List Frame) (xsValid : Compatible base xs) (xsSuf : xs <:+ rows)
      (xsLen : xs.length≤depth+1) : total (M:=M) base u f resident xs≤ majorant N xs.length := by
    induction xs with
    | nil =>
      unfold total cap
      change (∑q∈intervalPrimes base base,_)≤0
      have empty : intervalPrimes base base=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
        exact (not_lt_of_ge hi) lo
      rw [empty,sum_empty]
    | cons R rs ih =>
      have small : rs.length≤depth := by simp only [List.length_cons] at xsLen; omega
      have suffix : rs <:+ rows := (show rs <:+ R::rs from ⟨[R],rfl⟩).trans xsSuf
      have old := ih xsValid.2.2.2 suffix (small.trans (Nat.le_succ _))
      let a := total (M:=M) base u f resident rs
      have a0 := nonnegative (M:=M) base u f resident rs
      have a1 : a≤1 := old.trans (priceAt _ small).1
      have root : a≤ sqrt a := by
        have r : sqrt (a^2)≤ sqrt a := sqrt_le_sqrt (by rw [pow_two]; exact mul_le_of_le_one_right a0 a1)
        rwa [sqrt_sq a0] at r
      have fee := debit R rs xsSuf
      change added (M:=M) u f resident R rs≤factor N*(seed N+sqrt a) at fee
      have duplicate : a≤factor N*(seed N+sqrt a) :=
        root.trans ((le_add_of_nonneg_left seed0).trans
          (le_mul_of_one_le_left (add_nonneg seed0 (sqrt_nonneg _)) coef))
      have step : a+added (M:=M) u f resident R rs≤(2*factor N)*(seed N+sqrt a) :=
        (add_le_add duplicate fee).trans_eq (by ring)
      rw [carry base u f resident R rs xsValid,List.length_cons]
      exact step.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (sqrt_le_sqrt old) (seed N)) (by unfold factor; positivity))
  have done := bound rows valid (by exact ⟨[],rfl⟩) eqLength.le
  rw [eqLength] at done
  exact done.trans (priceAt depth le_rfl).2

end WideReachedSuffixDebitCm

#print axioms WideReachedSuffixDebitCm.carry
#print axioms WideReachedSuffixDebitCm.eventual
