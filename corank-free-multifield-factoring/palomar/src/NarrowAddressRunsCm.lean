/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupFramesCm
public import NarrowGroupSliceCm

@[expose] public section

/-! Consecutive requests at the same address share one census header.
The executable frame writer decides when to print the separator. -/
noncomputable section
namespace NarrowAddressRunsCm

open BitTape BitTape.Packing
open NarrowAddressRequestCm (Address address)
open NarrowGroupFramesCm (Job template groupInput emitted stream)

structure Group (N : ℕ) where
  head : Job N
  tail : List (Job N)

def Group.jobs {N : ℕ} (g : Group N) := g.head::g.tail

def Group.addr {N : ℕ} (g : Group N) : Address := address g.head.request

def Group.valid {N : ℕ} (g : Group N) :=
  ∀ j∈g.tail, address j.request=g.addr

def Group.raw {N : ℕ} (g : Group N) := g.jobs.map template

def joined {N : ℕ} (groups : List (Group N)) := groups.flatMap Group.jobs

def requests {N : ℕ} (cap : ℕ) : List (Group N) → L
  | []=>[]
  | g::gs=>NarrowGroupSliceCm.stream (groupInput cap g.head) g.raw (requests cap gs)

inductive Valid {N : ℕ} : Option Address → List (Group N) → Prop
  | nil (old : Option Address) : Valid old []
  | cons {old : Option Address} {g : Group N} {gs : List (Group N)}
      (diff : old≠some g.addr) (same : g.valid) (tail : Valid (some g.addr) gs) :
      Valid old (g::gs)

theorem stop {N : ℕ} (cap : ℕ) (groups : List (Group N)) :
    (requests cap groups).head?=none ∨ (requests cap groups).head?=some .sep := by
  cases groups
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem inside {N : ℕ} (cap : ℕ) (a : Address) (xs ys : List (Job N))
    (same : ∀ j∈xs,address j.request=a) :
    stream cap (some a) (xs++ys)=batch template xs++stream cap (some a) ys := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    have eq := same j List.mem_cons_self
    have tail := ih (fun j h=>same j (List.mem_cons_of_mem _ h))
    simp only [List.cons_append,stream,emitted,eq,ite_true,List.nil_append,
      batch,List.flatMap_cons,List.append_assoc] at ⊢
    rw [←batch,tail]

theorem exact_stream {N : ℕ} (cap : ℕ) {old : Option Address} {gs : List (Group N)}
    (ok : Valid old gs) : stream cap old (joined gs)=requests cap gs := by
  induction ok with
  | nil => rfl
  | @cons old g gs diff same tail ih =>
    change stream cap old (g.head::(g.tail++joined gs))=_
    change old≠some (address g.head.request) at diff
    change (∀ j∈g.tail,address j.request=address g.head.request) at same
    rw [stream, inside cap (address g.head.request) g.tail (joined gs) same]
    change stream cap (some (address g.head.request)) (joined gs)=_ at ih
    rw [ih]
    simp only [emitted,ite_eq_right diff,requests,NarrowGroupSliceCm.stream,Group.raw,
      Group.jobs,batch,List.map_cons,List.flatMap_cons,id_eq,List.cons_append,
      List.append_assoc,List.flatMap_map]

theorem exists_valid {N : ℕ} (js : List (Job N)) :
    ∃ gs, joined gs=js ∧ Valid none gs := by
  induction js with
  | nil => exact ⟨[],rfl,.nil _⟩
  | cons j js ih =>
    obtain ⟨gs,eq,valid⟩ := ih
    cases valid with
    | nil => exact ⟨[⟨j,[]⟩],by simp only [←eq];rfl,
        .cons (by nofun) (by intro i h; cases h) (.nil _)⟩
    | @cons _ g gs _ same tail =>
      by_cases h : address j.request=g.addr
      · let merged : Group N := ⟨j,g.jobs⟩
        have addr : merged.addr=g.addr := h
        have all : merged.valid := by
          intro i hi
          change i∈g.head::g.tail at hi
          rcases List.mem_cons.mp hi with rfl|hi
          · exact addr.symm
          · exact (same i hi).trans addr.symm
        exact ⟨merged::gs,congrArg (j::·) eq,.cons (by nofun) all (addr.symm ▸ tail)⟩
      · let one : Group N := ⟨j,[]⟩
        have distinct : some one.addr≠some g.addr := fun eq=>h (Option.some.inj eq)
        exact ⟨one::g::gs,congrArg (j::·) eq,
          .cons (by nofun) (by intro i hi; cases hi) (.cons distinct same tail)⟩

end NarrowAddressRunsCm

#print axioms NarrowAddressRunsCm.exact_stream
#print axioms NarrowAddressRunsCm.exists_valid
