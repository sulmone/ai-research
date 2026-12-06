/-
Uses the factor-label ordering of ClauseBound/Inst/Half.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import DLP.Space.PartitionIndex
public import ClauseBound.Inst.HalfLabs
public import ToTuring.Lib.Int
public import ClauseBound.Inst.RecArith

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Groundwork Groundwork.Prog ClauseBound.Part ClauseBound.Inst.Half ClauseBound.Inst.Rec

abbrev LabelState := ℕ × Option (ℕ × ℕ)

def labelStep (count : ℕ → ℕ) (s : LabelState) (j : ℕ) : LabelState :=
  if s.2.isSome then s
  else if s.1 < count j then (s.1, some (j, s.1))
  else (s.1 - count j, none)

def indexBlock (count : ℕ → ℕ) (blocks : List ℕ) (rank : ℕ) : Option (ℕ × ℕ) :=
  (blocks.foldl (labelStep count) (rank, none)).2

private theorem labelStep_found (count : ℕ → ℕ) (rank : ℕ) (result : ℕ × ℕ)
    (blocks : List ℕ) :
    blocks.foldl (labelStep count) (rank, some result) = (rank, some result) := by
  induction blocks with
  | nil => rfl
  | cons j blocks ih => simpa [labelStep] using ih

private theorem indexBlock_spec {β : Type} (count : ℕ → ℕ)
    (blocks : List ℕ) (rank : ℕ) (values : ℕ → List β)
    (hc : ∀ j ∈ blocks, (values j).length = count j) :
    (indexBlock count blocks rank).bind (fun p => (values p.1)[p.2]?) =
      (blocks.flatMap values)[rank]? := by
  induction blocks generalizing rank with
  | nil => simp [indexBlock]
  | cons j blocks ih =>
    have he := hc j List.mem_cons_self
    have hrest := fun n hn => hc n (List.mem_cons_of_mem j hn)
    simp only [indexBlock, List.foldl_cons, List.flatMap_cons, labelStep, Option.isSome_none,
      Bool.false_eq_true, ite_false]
    by_cases h : rank < count j
    · rw [ite_eq_left h, labelStep_found, List.getElem?_append_left (by omega)]
      rfl
    · rw [ite_eq_right h, List.getElem?_append_right (by omega), he]
      exact ih _ hrest

/-- Number of labels in block `j`, using one count-table lookup. -/
def labelCount (counts : List (List ℕ)) (tr : Bool) (h : ℕ) (s : ℤ) (j : ℕ) : ℕ :=
  let w := wOf tr h s j
  if 0 ≤ w then countAt counts w.toNat w.toNat else 0

/-- Read a factor label in the block order of ETH's `labs`. -/
def partitionLabelAt (counts : List (List ℕ)) (tr : Bool) (h : ℕ)
    (s : ℤ) (rank : ℕ) : Option (ℕ × List ℕ) :=
  (indexBlock (labelCount counts tr h s) (List.range (2 * h + 1)) rank).map fun p =>
    let w := min (wOf tr h s p.1).toNat (4 * h)
    (p.1, partitionAt counts w w p.2)

private theorem indexBlock_some {count : ℕ → ℕ} {blocks : List ℕ} {rank j i : ℕ}
    (e : indexBlock count blocks rank = some (j, i)) :
    j ∈ blocks ∧ i < count j := by
  induction blocks generalizing rank with
  | nil => simp [indexBlock] at e
  | cons b blocks ih =>
    simp only [indexBlock, List.foldl_cons, labelStep, Option.isSome_none,
      Bool.false_eq_true, ite_false] at e
    by_cases h : rank < count b
    · rw [ite_eq_left h, labelStep_found] at e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact ⟨List.mem_cons_self, h⟩
    · rw [ite_eq_right h] at e
      obtain ⟨hj, hi⟩ := ih e
      exact ⟨List.mem_cons_of_mem _ hj, hi⟩

theorem partitionLabelAt_eq (tr : Bool) (h : ℕ) (s : ℤ) (rank : ℕ)
    (hs : |s| ≤ 2 * (h : ℤ)) :
    partitionLabelAt (partitionCounts (4 * h) (4 * h)) tr h s rank =
      (labs (allTab (4 * h)) tr h s)[rank]? := by
  let T := partitionCounts (4 * h) (4 * h)
  let blocks := List.range (2 * h + 1)
  let values (j : ℕ) : List (ℕ × List ℕ) :=
    if 0 ≤ wOf tr h s j then ((allTab (4 * h)).getD (wOf tr h s j).toNat []).map fun a => (j, a) else []
  have hW {j : ℕ} (hj : j ∈ blocks) : (wOf tr h s j).toNat ≤ 4 * h := by
    have hj' := List.mem_range.mp hj
    have hs' := abs_le.mp hs
    cases tr <;> simp [wOf] <;> omega
  have hcount (j : ℕ) (hj : j ∈ blocks) : (values j).length = labelCount T tr h s j := by
    simp only [values, labelCount]
    split
    · rw [allTab_getD (hW hj), List.length_map, countAt_partitionCounts (hW hj) (hW hj), partsOf]
    · rfl
  change (indexBlock (labelCount T tr h s) blocks rank).map _ = (blocks.flatMap values)[rank]?
  rw [← indexBlock_spec _ _ _ _ hcount]
  generalize he : indexBlock (labelCount T tr h s) blocks rank = block
  cases block with
  | none => rfl
  | some p =>
    obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi⟩ := indexBlock_some he
    have h0 : 0 ≤ wOf tr h s j := by
      by_contra hn
      simp [labelCount, hn] at hi
    simp only [Option.map_some, Option.bind_some, values, ite_eq_left h0]
    rw [allTab_getD (hW hj)]
    have hi' : i < (partsOf (wOf tr h s j).toNat).length := by
      simpa [labelCount, h0, T, countAt_partitionCounts (hW hj) (hW hj), partsOf] using hi
    have hi'' : i < (partsLe (wOf tr h s j).toNat (wOf tr h s j).toNat).length := hi'
    rw [min_eq_left (hW hj)]
    rw [partitionAt_eq (hW hj) (hW hj) hi'']
    simp [partsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'']

private theorem indexBlock_rank_le (count : ℕ → ℕ) (blocks : List ℕ) (rank : ℕ) :
    let out := blocks.foldl (labelStep count) (rank, none)
    out.1 ≤ rank ∧ ∀ j i, out.2 = some (j, i) → i ≤ rank := by
  induction blocks generalizing rank with
  | nil => simp
  | cons j blocks ih =>
    simp only [List.foldl_cons, labelStep, Option.isSome_none, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [labelStep_found]
      refine ⟨le_rfl, fun b i h => ?_⟩
      exact (congrArg Prod.snd (Option.some.inj h)).symm.le
    · exact ⟨(ih _).1.trans (Nat.sub_le ..), fun j i h =>
        ((ih _).2 j i h).trans (Nat.sub_le ..)⟩

private theorem indexBlock_polyT {α : Type} [Enc α] {count : α → ℕ → ℕ}
    {blocks : α → List ℕ} {rank : α → ℕ}
    (hc : PolyT fun p : α × ℕ => count p.1 p.2) (hl : PolyT blocks) (hr : PolyT rank) :
    PolyT fun x => indexBlock (count x) (blocks x) (rank x) := by
  obtain ⟨u, hu, _, hule⟩ := hl.len_bound
  obtain ⟨v, hv, _, hvle⟩ := hr.len_bound
  have hstep : PolyT fun p : α × LabelState × ℕ => labelStep (count p.1) p.2.1 p.2.2 := by
    have hc' := hc.comp (g := fun p : α × LabelState × ℕ => (p.1, p.2.2)) (by fun_prop)
    unfold labelStep
    fun_prop
  have hfold : PolyT fun x => (blocks x).foldl (labelStep (count x)) ((rank x), none) := by
    refine PolyT.foldl hl (PolyT.prodMk hr (PolyT.const none)) hstep
      ⟨fun n => 2 * v n + u n + 8, (((PB.const 2).mul hv).add hu).add (PB.const 8), ?_⟩
    intro x j
    let L := (blocks x).take j
    let out := L.foldl (labelStep (count x)) (rank x, none)
    obtain ⟨hR, hI⟩ := indexBlock_rank_le (count x) L (rank x)
    have h1 := (len_nat_mono hR).trans (hvle x)
    change len out.1 ≤ v (len x) at h1
    rw [len_pair]
    change len out.1 + len out.2 + 2 ≤ 2 * v (len x) + u (len x) + 8
    cases e : out.2 with
    | none =>
      rw [len_none]
      omega
    | some p =>
      obtain ⟨b, i⟩ := p
      have h2 := (len_nat_mono (hI b i e)).trans (hvle x)
      have hmem := (indexBlock_some (show indexBlock (count x) L (rank x) = some (b, i) from e)).1
      have h3 := (len_le_of_mem (List.mem_of_mem_take hmem)).trans (hule x)
      rw [len_some, len_pair]
      omega
  exact hfold.snd

theorem countAt_polyT {α : Type} [Enc α] {counts : α → List (List ℕ)} {w k : α → ℕ}
    (ht : PolyT counts) (hw : PolyT w) (hk : PolyT k) :
    PolyT fun x => countAt (counts x) (w x) (k x) := by
  unfold countAt
  fun_prop

private theorem wOf_polyT : PolyT fun p : Bool × ℕ × ℤ × ℕ =>
    wOf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold wOf
  fun_prop

private theorem labelCount_polyT {α : Type} [Enc α] {counts : α → List (List ℕ)}
    {tr : α → Bool} {h : α → ℕ} {s : α → ℤ}
    (ht : PolyT counts) (hb : PolyT tr) (hh : PolyT h) (hs : PolyT s) :
    PolyT fun p : α × ℕ => labelCount (counts p.1) (tr p.1) (h p.1) (s p.1) p.2 := by
  have hw := wOf_polyT.comp (g := fun p : α × ℕ => (tr p.1, h p.1, s p.1, p.2)) (by fun_prop)
  have hc := countAt_polyT (ht.comp PolyT.id'.fst) hw.toNat hw.toNat
  unfold labelCount
  exact PolyT.ite' (PolyT.decide_leZ (PolyT.const 0) hw) hc (PolyT.const 0)

/-- Label lookup is polynomial-time using the count table and unary h. -/
theorem partitionLabelAt_polyT {α : Type} [Enc α] {counts : α → List (List ℕ)}
    {tr : α → Bool} {h : α → ℕ} {s : α → ℤ} {rank : α → ℕ}
    (ht : PolyT counts) (hb : PolyT tr) (hh : Unary h) (hs : PolyT s) (hr : PolyT rank) :
    PolyT fun x => partitionLabelAt (counts x) (tr x) (h x) (s x) (rank x) := by
  let w (p : α × (ℕ × ℕ)) := min (wOf (tr p.1) (h p.1) (s p.1) p.2.1).toNat (4 * h p.1)
  have hnat := hh.poly
  have hwIn : PolyT fun p : α × (ℕ × ℕ) => (tr p.1, h p.1, s p.1, p.2.1) := by fun_prop
  have hw : PolyT fun p : α × (ℕ × ℕ) => (wOf (tr p.1) (h p.1) (s p.1) p.2.1).toNat :=
    (wOf_polyT.comp hwIn).toNat
  have hdim : Unary fun p : α × (ℕ × ℕ) => h p.1 := hh.comp PolyT.id'.fst
  have hwu : Unary w := unary_min_right hw ((Unary.const 4).mul hdim)
  have hbdy : PolyT fun p : α × (ℕ × ℕ) => (p.2.1, partitionAt (counts p.1) (w p) (w p) p.2.2) :=
    PolyT.prodMk PolyT.id'.snd.fst
      (partitionAt_polyT (ht.comp PolyT.id'.fst) hwu hwu PolyT.id'.snd.snd)
  have hl := PolyT.range (((Unary.const 2).mul hh).add (Unary.const 1))
  have hc : PolyT fun p : α × ℕ => labelCount (counts p.1) (tr p.1) (h p.1) (s p.1) p.2 :=
    labelCount_polyT ht hb hnat hs
  have hindex : PolyT fun x => indexBlock (labelCount (counts x) (tr x) (h x) (s x))
      (List.range (2 * h x + 1)) (rank x) := indexBlock_polyT hc hl hr
  exact PolyT.optionMap hbdy hindex

end DLP.Space
