/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidTape

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidDebit

open Filter Finset
open scoped Classical Topology
open Wave3GPrivateTenPaidReport (Coins advance)
open Wave3GPrivateTenPaidScan
open Wave3GPrivateTenCentered (primes)
open Wave3GPrivateTenCenteredPrefix (quotaForms window)
open Wave3GPrivateTenCenteredVisit (before)
open Wave3GPrivateTenEntropy (count)
open MainPrivateScreenReports (State)
open MainPrivateCounterReserve (debit debit_mono)
open KalaiClassLaw

set_option maxHeartbeats 3500000
set_option maxRecDepth 14500

def truePass (N a : ℕ) (j : Fin 10) : Prop := count N j≤(window N a j).card

def prefixReady (N a : ℕ) : List (Fin 10) → Fin 10 → Prop
  | [], _ => False
  | j::rest,k => k=j ∨ truePass N a j ∧ prefixReady N a rest k

def Reserved (N a : ℕ) (l : List (Fin 10)) (caps used : Counts) : Prop :=
  ∀ j,used j+debit (prefixReady N a l j)≤caps j

def Within (N a : ℕ) (l : List (Fin 10)) (used final : Counts) : Prop :=
  ∀ j,final j≤used j+debit (prefixReady N a l j)

def withinResult {N a : ℕ} (l : List (Fin 10)) (used : Counts) : ScanResult N a→Prop
  | .discarded final => Within N a l used final
  | .launch final _ _ => Within N a l used final
  | .exhausted _ => False

private theorem sound {N a : ℕ} {j : Fin 10} (s : State a) (h : passes N j s) :
    truePass N a j := by
  apply h.trans (card_le_card _)
  intro p hp
  obtain ⟨known,tag⟩ := mem_inter.mp hp
  exact mem_filter.mpr ⟨tag,(s.prime_dvd known).2⟩

private theorem prefix_mem {N a : ℕ} {l : List (Fin 10)} {j : Fin 10}
    (h : prefixReady N a l j) : j∈l := by
  induction l with
  | nil => exact h.elim
  | cons i rest ih =>
    rcases h with same|⟨_,tail⟩
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr (ih tail))

private theorem headReady {N a : ℕ} {j : Fin 10} {rest : List (Fin 10)} :
    prefixReady N a (j::rest) j := Or.inl rfl

private theorem head_debit (used : Counts) (N a : ℕ) (j : Fin 10) (rest : List (Fin 10)) :
    Within N a (j::rest) used (Function.update used j (used j+1)) := by
  intro k
  by_cases h : k=j
  · subst k
    simp [debit,headReady]
  · simpa only [Function.update_of_ne h] using
      (Nat.le_add_right (used k) (debit (prefixReady N a (j::rest) k)))

private theorem step_debit (used : Counts) {N a : ℕ} {j : Fin 10} {rest : List (Fin 10)}
    (ne : j∉rest) (pass : truePass N a j) (k : Fin 10) :
    Function.update used j (used j+1) k+debit (prefixReady N a rest k) =
      used k+debit (prefixReady N a (j::rest) k) := by
  by_cases h : k=j
  · subst k
    have never : ¬prefixReady N a rest j := fun h => ne (prefix_mem h)
    simp [debit,headReady,never]
  · have equiv : prefixReady N a (j::rest) k ↔ prefixReady N a rest k := by simp [prefixReady,h,pass]
    simp only [Function.update_of_ne h,equiv]

theorem scan_accounted {N a : ℕ} {B : ℚ} (caps used : Counts)
    (l : List (Fin 10)) (d : l.Nodup) (state : State a) (g : Tape N B l)
    (credit : Reserved N a l caps used) :
    withinResult l used (scan caps l used state g) := by
  induction l generalizing used state with
  | nil =>
    have base : Within N a [] used used := fun j => Nat.le_add_right _ _
    by_cases h : launchable N state
    · simpa only [scan,dite_eq_left h,withinResult] using base
    · simpa only [scan,dite_eq_right h,withinResult] using base
  | cons j rest ih =>
    have unique := List.nodup_cons.mp d
    have space : used j<caps j := by
      have h := credit j
      simp only [debit,ite_eq_left (headReady (j:=j) (rest:=rest) (N:=N) (a:=a))] at h
      exact Nat.lt_of_succ_le h
    let next := advance state g.1
    let past := Function.update used j (used j+1)
    change withinResult (j::rest) used (scan caps (j::rest) used state g)
    simp only [scan,ite_eq_left space]
    change withinResult (j::rest) used
      (if passes N j next then scan caps rest past next g.2 else .discarded past)
    by_cases h : passes N j next
    · rw [ite_eq_left h]
      have charge := step_debit used unique.1 (sound next h)
      have remaining : Reserved N a rest caps past :=
        fun k => (charge k).le.trans (credit k)
      have H := ih past unique.2 next g.2 remaining
      have merge (f : Counts) (w : Within N a rest past f) : Within N a (j::rest) used f :=
        fun k => (w k).trans_eq (charge k)
      cases e : scan caps rest past next g.2 with
      | discarded f => rw [e] at H; exact merge f H
      | launch f _ _ => rw [e] at H; exact merge f H
      | exhausted _ => rw [e] at H; exact H
    · rw [ite_eq_right h]
      exact head_debit used N a j rest

private theorem prefixOrder {N a : ℕ} {l : List (Fin 10)}
    (strict : l.Pairwise (· < ·)) (j : Fin 10) :
    prefixReady N a l j ↔ j∈l ∧ ∀ k∈l,k<j→truePass N a k := by
  induction l with
  | nil => simp [prefixReady]
  | cons i rest ih =>
    have h := List.pairwise_cons.mp strict
    rw [prefixReady,ih h.2,List.mem_cons]
    constructor
    · rintro (rfl|⟨p,inside,tail⟩)
      · refine ⟨Or.inl rfl,fun k hk lt => ?_⟩
        rcases List.mem_cons.mp hk with eq|inside
        · exact (lt_irrefl _ (eq ▸ lt)).elim
        · exact (not_lt_of_ge (h.1 k inside).le lt).elim
      · refine ⟨Or.inr inside,fun k hk lt => ?_⟩
        rcases List.mem_cons.mp hk with rfl|m
        · exact p
        · exact tail k m lt
    · rintro ⟨rfl|m,p⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p i (List.mem_cons_self ..) (h.1 j m),m,
          fun k hk lt => p k (List.mem_cons_of_mem i hk) lt⟩

theorem printed_prefix {N : ℕ} (z : Reduced N) (j : Fin 10) :
    prefixReady N z.a order j ↔ z∈quotaForms N (before j) := by
  have strict : order.Pairwise (· < ·) := by decide
  rw [prefixOrder strict]
  simp only [order,List.mem_finRange,true_and,quotaForms,mem_filter,mem_univ,before,mem_Iio,truePass,true_implies]

/-- Every visit is charged against the same numerically truthful
centered prefix count used in the physical array bound. -/
theorem printed_accounted {N : ℕ} {B : ℚ} (z : Reduced N)
    (caps used : Counts) (state : State z.a) (g : Tape N B order)
    (credit : ∀ j,used j+debit (z∈quotaForms N (before j))≤caps j) :
    withinResult order used (scan caps order used state g) := by
  apply scan_accounted caps used order (by decide) state g
  intro j
  simpa only [printed_prefix] using credit j

end Wave3GPrivateTenPaidDebit

#print axioms Wave3GPrivateTenPaidDebit.printed_accounted
