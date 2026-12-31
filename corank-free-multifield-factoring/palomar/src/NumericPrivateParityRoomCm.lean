/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenPrivateParityCm
public import BitYFlagToggle
public import Batteries.Tactic.OpenPrivate
import all TenScreenPrivateParityCm
import all BitYFlagToggle

@[expose] public section

/-! Give a uniform binary width and list length for the actual rational
parity codes and final private-row append. -/
noncomputable section
namespace NumericPrivateParityRoomCm

open BitTape BitXCode
open MainPrivateScreenReports (State)
open MultiFieldAlignmentCm (Column)
open SparseParityRuns (Entry flags)
open TenScreenPrivateParityCm (entries codes publicRow)
open private list_eq from TenScreenPrivateParityCm

set_option maxRecDepth 25000
set_option maxHeartbeats 4500000

theorem entries_fit {a N : ℕ} (s : State a) (fit : a ≤ N) :
    ∀ e ∈ entries s.factors, e.1.code.size ≤ 2*N.size := by
  intro e member
  rw [entries] at member
  obtain ⟨q,inside,rfl⟩ := List.mem_map.mp member
  have factor := (BitYScreen.factors_width s q inside).trans (Nat.size_le_size fit)
  have code : (Column.rational q.1).code = q.1*q.1 := by
    cases q.1 <;> simp [Column.code,Nat.pair]
  change (Column.rational q.1).code.size ≤ _
  rw [code]
  exact (BitYArithmetic.size_mul _ _).trans (by omega)

private theorem flag_width {fs : SmallPart.Factors} {w : ℕ}
    (fits : ∀ e ∈ entries fs, e.1.code.size ≤ w) {c : Column}
    (seen : c ∈ flags Column.code (entries fs)) :
    c.code.size ≤ w := by
  rw [flags] at seen
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp seen
  have retained := (List.mem_filter.mp mem).1
  have original := SparseParityRuns.combined_keys Column.code retained
  obtain ⟨q,h,equal⟩ := List.mem_map.mp original
  rw [← equal]
  have same := List.mergeSort_perm (entries fs) (fun x y : Entry Column => decide (x.1.code ≤ y.1.code))
  exact fits q (same.mem_iff.mp h)

theorem codes_room {a N : ℕ} (s : State a) (fit : a ≤ N) :
    (codes s.factors).length ≤ N.size ∧ ∀ k ∈ codes s.factors,k.size ≤ 2*N.size := by
  constructor
  · unfold codes
    rw [List.length_map]
    apply (BitYFlag.reduced_size Column.code Column.code_injective _).trans
    simpa only [entries,List.length_map] using (BitYScreen.limits s).2.1.trans (Nat.size_le_size fit)
  · intro k mem
    rw [codes] at mem
    obtain ⟨c,inside,rfl⟩ := List.mem_map.mp mem
    exact flag_width (entries_fit s fit) inside

theorem reported_room {a N : ℕ} (s : State a) (fit : a ≤ N) :
    (publicRow s.factors).length ≤ N.size+1 ∧ ∀ k ∈ publicRow s.factors,k.size ≤ 2*N.size+2 := by
  obtain ⟨count,width⟩ := codes_room s fit
  change (0 :: (codes s.factors).map Nat.succ).length ≤ _ ∧
    ∀ k ∈ (0 :: (codes s.factors).map Nat.succ), k.size ≤ _
  constructor
  · simpa only [List.length_cons,List.length_map] using Nat.add_le_add_right count 1
  · intro k member
    rcases List.mem_cons.mp member with rfl | inside
    · simp
    · obtain ⟨p,seen,rfl⟩ := List.mem_map.mp inside
      have add := BitYArithmetic.size_add p 1
      have bounded := width p seen
      rw [Nat.size_one] at add
      change (p+1).size ≤ _
      omega

private theorem row_width (ks : List ℕ) (w : ℕ) (fit : ∀ k ∈ ks,k.size ≤ w) :
    TreeIO.width (PrivateParityColumnCm.row ks) ≤ 1 + ks.length*(4*w+2) := by
  induction ks with
  | nil => simp [PrivateParityColumnCm.row,TreeIO.nil_width]
  | cons k ks ih =>
    have one := Genus.width_num k
    have small := fit k List.mem_cons_self
    have rest := ih (fun j mem => fit j (List.mem_cons_of_mem _ mem))
    change TreeIO.width (.pair (num k) (PrivateParityColumnCm.row ks)) ≤ _
    rw [TreeIO.pair_width,List.length_cons,Nat.succ_mul]
    omega

private theorem fee_bound (ks : List ℕ) (w : ℕ) (fit : ∀ k ∈ ks,k.size ≤ w) :
    PrivateParityColumnCm.fee ks ≤ 8 + ks.length*(15*w+35) := by
  induction ks with
  | nil => simp [PrivateParityColumnCm.fee]
  | cons k ks ih =>
    let unit := 15*w+35
    have one : 15*k.size+35 ≤ unit := by
      have fitK := fit k List.mem_cons_self
      unfold unit
      omega
    have rest : PrivateParityColumnCm.fee ks ≤ 8+ks.length*unit :=
      ih (fun j mem => fit j (List.mem_cons_of_mem _ mem))
    change (15*k.size+35) + PrivateParityColumnCm.fee ks ≤ 8+(ks.length+1)*unit
    have expanded : (ks.length+1)*unit = ks.length*unit+unit := by
      rw [Nat.add_mul,Nat.one_mul]
    rw [expanded]
    exact (Nat.add_le_add one rest).trans_eq (by ac_rfl)

theorem report_width {a N : ℕ} (s : State a) (fit : a ≤ N) :
    TreeIO.width (BitYPrivate.listTree num (publicRow s.factors)) ≤
      1+(N.size+1)*(4*(2*N.size+2)+2) := by
  obtain ⟨count,width⟩ := reported_room s fit
  rw [← list_eq]
  exact (row_width _ _ width).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)

theorem report_fee {a N : ℕ} (s : State a) (fit : a ≤ N) :
    PrivateParityColumnCm.fee (codes s.factors) ≤ 8+N.size*(30*N.size+35) := by
  obtain ⟨count,width⟩ := codes_room s fit
  have bill := (fee_bound _ _ width).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  have price : 15*(2*N.size) = 30*N.size := by omega
  simpa only [price] using bill

end NumericPrivateParityRoomCm

#print axioms NumericPrivateParityRoomCm.entries_fit
#print axioms NumericPrivateParityRoomCm.report_width
#print axioms NumericPrivateParityRoomCm.report_fee
