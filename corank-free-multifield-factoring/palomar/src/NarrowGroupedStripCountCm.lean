/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAddressRunsCm

@[expose] public section

/-! The runtime group marker counts chronological address changes.
Removing rejected rows or probe-less requests cannot increase the
count. A single drawn address contributes at most one group. -/
noncomputable section
namespace NarrowGroupedStripCountCm

open NarrowAddressRequestCm (Address address)
open NarrowAddressRunsCm (Group Valid joined)
open NarrowGroupFramesCm (Job)

set_option maxRecDepth 28000
set_option maxHeartbeats 3600000

def advance (old : Option Address) (a : Address) : ℕ := if old=some a then 0 else 1

def changes : Option Address→List Address→ℕ
  | _,[] => 0
  | old,a::as => advance old a+changes (some a) as

private theorem advance_skip (old : Option Address) (a b : Address) :
    advance old b≤advance old a+advance (some a) b := by
  by_cases first : old=some a
  · simp [advance,first]
  · have cap : advance old b≤1 := by unfold advance; split <;> omega
    have eq : advance old a=1 := by simp only [advance,ite_eq_right first]
    rw [eq]
    exact cap.trans (Nat.le_add_right _ _)

private theorem changes_skip (old : Option Address) (a : Address) (xs : List Address) :
    changes old xs≤advance old a+changes (some a) xs := by
  cases xs with
  | nil => exact Nat.zero_le _
  | cons b bs =>
    have tally := advance_skip old a b
    simp only [changes]
    omega

theorem sublist {xs ys : List Address} (filter : xs.Sublist ys) (old : Option Address) :
    changes old xs≤changes old ys := by
  induction filter generalizing old with
  | slnil => exact le_rfl
  | @cons xs ys a filter ih =>
    exact (ih old).trans (changes_skip old a ys)
  | @cons_cons xs ys a filter ih =>
    exact Nat.add_le_add_left (ih (some a)) _

private theorem inside (a : Address) (xs ys : List Address) (agree : ∀ b∈xs,b=a) :
    changes (some a) (xs++ys)=changes (some a) ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have eq := agree b List.mem_cons_self
    subst b
    simp only [List.cons_append,changes,advance,ite_true,zero_add]
    exact ih (fun q mem=>agree q (List.mem_cons_of_mem _ mem))

theorem runs {N : ℕ} {old : Option Address} {gs : List (Group N)} (valid : Valid old gs) :
    gs.length=changes old ((joined gs).map (fun j=>address j.request)) := by
  induction valid with
  | nil => rfl
  | @cons old g gs diff same later ih =>
    simp only [joined,List.flatMap_cons,Group.jobs,List.cons_append,List.map_cons,List.map_append,List.length_cons]
    change gs.length+1=
      changes old (g.addr::(g.tail.map (fun j=>address j.request)++(joined gs).map (fun j=>address j.request)))
    have agree : ∀ q∈g.tail.map (fun j=>address j.request),q=g.addr := by
      intro q found
      obtain ⟨j,used,equal⟩ := List.mem_map.mp found
      exact equal ▸ same j used
    rw [changes,inside g.addr _ _ agree,←ih,advance,ite_eq_right diff,Nat.add_comm]

theorem block_count (old : Option Address) (blocks : List (List Address))
    (grouped : ∀ xs∈blocks,∃ a,∀ b∈xs,b=a) :
    changes old blocks.flatten≤blocks.length := by
  induction blocks generalizing old with
  | nil => exact le_rfl
  | cons xs tail ih =>
    have rest := fun last=>ih last (fun ys h=>grouped ys (List.mem_cons_of_mem _ h))
    obtain ⟨a,same⟩ := grouped xs List.mem_cons_self
    cases xs with
    | nil => exact (rest old).trans (Nat.le_succ _)
    | cons b bs =>
      have eq := same b List.mem_cons_self
      subst b
      have all : ∀ q∈bs,q=a := fun q h=>same q (List.mem_cons_of_mem _ h)
      change advance old a+changes (some a) (bs++tail.flatten)≤tail.length+1
      rw [inside a bs _ all]
      have one : advance old a≤1 := by unfold advance; split <;> omega
      have bound := rest (some a)
      omega

theorem kept_runs {N : ℕ} {gs : List (Group N)} (valid : Valid none gs)
    (blocks : List (List Address)) (grouped : ∀ xs∈blocks,∃ a,∀ b∈xs,b=a)
    (kept : ((joined gs).map (fun j=>address j.request)).Sublist blocks.flatten) :
    gs.length≤blocks.length := by
  rw [runs valid]
  exact (sublist kept none).trans (block_count none blocks grouped)

theorem kept_fields {N : ℕ} (gs : List (Group N)) (blocks : List (List Address)) (size : ℕ)
    (bounded : ∀ xs∈blocks,xs.length≤ size)
    (kept : ((joined gs).map (fun j=>address j.request)).Sublist blocks.flatten) :
    (joined gs).length≤blocks.length*size := by
  have observed := kept.length_le
  rw [List.length_map] at observed
  refine observed.trans ?_
  clear kept observed
  induction blocks with
  | nil => simp
  | cons xs tail ih =>
    have head := bounded xs List.mem_cons_self
    have rest := ih (fun ys hy=>bounded ys (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

end NarrowGroupedStripCountCm

#print axioms NarrowGroupedStripCountCm.kept_runs
#print axioms NarrowGroupedStripCountCm.kept_fields
