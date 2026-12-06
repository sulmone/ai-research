/-
Uses the order and recurrence of ClauseBound/Part/ListP.lean and the table
construction of ClauseBound/Inst/HalfPart.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ClauseBound.Inst.CertHalfPart

@[expose] public section

namespace DLP.Space

open Groundwork ClauseBound.Part ClauseBound.Inst.Half

def countStep (k : ℕ) (old row : List ℕ) (w : ℕ) : List ℕ :=
  row ++ [old.getD w 0 + if k ≤ w then row.getD (w - k) 0 else 0]

def countRow (W k : ℕ) (old : List ℕ) : List ℕ :=
  (List.range (W + 1)).foldl (countStep k old) []

def baseRow (W : ℕ) : List ℕ :=
  (List.range (W + 1)).map fun w => if w = 0 then 1 else 0

/-- The table of counts of partitions of weight at most `W` with parts
bounded by `K`. The row indexed by `k` contains the bounds for parts ≤ `k`. -/
def partitionCounts (W K : ℕ) : List (List ℕ) :=
  (List.range K).foldl (fun rows k => rows ++ [countRow W (k + 1) (rows.getD k [])])
    [baseRow W]

private theorem countRow_prefix (W k j : ℕ) (hj : j ≤ W + 1) :
    (List.range j).foldl (countStep (k + 1)
      ((List.range (W + 1)).map fun w => (partsLe w k).length)) [] =
      (List.range j).map fun w => (partsLe w (k + 1)).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ (n := j), List.foldl_append, ih (by omega), List.map_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, countStep]
    rw [getD_map_range _ _ (by omega : j < W + 1), partsLe_succ, List.length_append]
    split_ifs with hk
    · rw [getD_map_range _ _ (by omega : j - (k + 1) < j), List.length_map]
    · simp

theorem partitionCounts_eq (W K : ℕ) :
    partitionCounts W K = (List.range (K + 1)).map fun k =>
      (List.range (W + 1)).map fun w => (partsLe w k).length := by
  induction K with
  | zero =>
    simp only [partitionCounts, List.range_zero, List.foldl_nil, baseRow, List.range_succ,
      List.nil_append, List.map_singleton, partsLe_zero_right]
    congr 2
    funext w
    split <;> rfl
  | succ K ih =>
    unfold partitionCounts at *
    rw [List.range_succ, List.foldl_append, ih, List.range_succ (n := K + 1), List.map_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil]
    rw [getD_map_range _ _ (by omega : K < K + 1)]
    rw [countRow, countRow_prefix W K (W + 1) le_rfl]

def countAt (counts : List (List ℕ)) (w k : ℕ) : ℕ :=
  (counts.getD k []).getD w 0

theorem countAt_partitionCounts {W K w k : ℕ} (hw : w ≤ W) (hk : k ≤ K) :
    countAt (partitionCounts W K) w k = (partsLe w k).length := by
  rw [countAt, partitionCounts_eq, getD_map_range _ _ (by omega : k < K + 1),
    getD_map_range _ _ (by omega : w < W + 1)]

abbrev UnrankState := ℕ × ℕ × ℕ × List ℕ

def unrankStep (counts : List (List ℕ)) (state : UnrankState) : UnrankState :=
  let (w, k, rank, selected) := state
  if k = 0 then state
  else
    let n := countAt counts w (k - 1)
    if rank < n then (w, k - 1, rank, selected)
    else if k ≤ w then (w - k, k, rank - n, k :: selected)
    else (w, k - 1, rank, selected)

/-- Look up a partition by rank using only the count table and one partial
partition. The index order is that of ETH's `partsLe`. -/
def partitionAt (counts : List (List ℕ)) (w k rank : ℕ) : List ℕ :=
  (((List.range (w + k)).foldl (fun state _ => unrankStep counts state)
    (w, k, rank, [])).2.2.2).reverse

private theorem unrankStep_spec {W K w k rank : ℕ} {selected : List ℕ}
    (hw : w ≤ W) (hk : k ≤ K) (h : rank < (partsLe w k).length) :
    let result := unrankStep (partitionCounts W K) (w, k, rank, selected)
    result.1 ≤ w ∧ result.2.1 ≤ k ∧
      (0 < k → result.1 + result.2.1 < w + k) ∧
      result.2.2.1 < (partsLe result.1 result.2.1).length ∧
      result.2.2.2.reverse ++ (partsLe result.1 result.2.1).getD result.2.2.1 [] =
        selected.reverse ++ (partsLe w k).getD rank [] := by
  cases k with
  | zero => simp [unrankStep, h]
  | succ k =>
    simp only [unrankStep, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [countAt_partitionCounts hw (by omega : k ≤ K)]
    by_cases hleft : rank < (partsLe w k).length
    · rw [ite_eq_left hleft]
      dsimp only
      refine ⟨le_rfl, by omega, by omega, hleft, ?_⟩
      rw [partsLe_succ, List.getD_append _ _ _ _ hleft]
    · rw [ite_eq_right hleft]
      have hkw : k + 1 ≤ w := by
        by_contra! hkw
        rw [partsLe_succ, ite_eq_right (by omega), List.append_nil] at h
        exact hleft h
      rw [ite_eq_left hkw]
      dsimp only
      have hright : rank - (partsLe w k).length < (partsLe (w - (k + 1)) (k + 1)).length := by
        rw [partsLe_succ, ite_eq_left hkw, List.length_append, List.length_map] at h
        omega
      refine ⟨Nat.sub_le .., le_rfl, by omega, hright, ?_⟩
      rw [partsLe_succ w k, ite_eq_left hkw, List.getD_append_right _ _ _ _ (by omega),
        List.reverse_cons, List.append_assoc]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hright, Option.map_some, Option.getD_some, List.singleton_append]

/-- Exact lookup without materializing any of the partitions preceding the
requested index. -/
theorem partitionAt_eq {W K w k rank : ℕ} (hw : w ≤ W) (hk : k ≤ K)
    (h : rank < (partsLe w k).length) :
    partitionAt (partitionCounts W K) w k rank = (partsLe w k).getD rank [] := by
  let T := partitionCounts W K
  have go (fuel w k rank : ℕ) (selected : List ℕ)
      (hw : w ≤ W) (hk : k ≤ K) (hr : rank < (partsLe w k).length)
      (hf : w + k ≤ fuel) :
      (((List.range fuel).foldl (fun state _ => unrankStep T state)
        (w, k, rank, selected)).2.2.2).reverse =
        selected.reverse ++ (partsLe w k).getD rank [] := by
    induction fuel generalizing w k rank selected with
    | zero =>
      have h0 : w = 0 := by omega
      have h1 : k = 0 := by omega
      subst w k
      have h2 : rank = 0 := by simpa [partsLe_zero_right] using hr
      subst rank
      simp [partsLe_zero_right]
    | succ fuel ih =>
      cases k with
      | zero =>
        have hrep (l : List ℕ) : l.foldl (fun state _ => unrankStep T state)
            (w, 0, rank, selected) = (w, 0, rank, selected) := by
          induction l with
          | nil => rfl
          | cons _ _ ih => simpa [unrankStep] using ih
        rw [hrep _]
        rw [partsLe_zero_right] at hr ⊢
        by_cases hw0 : w = 0
        · have : rank = 0 := by simpa [hw0] using hr
          simp [hw0, this]
        · simp [hw0] at hr
      | succ k =>
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        obtain ⟨hw', hk', hdecrease, hr', heq⟩ :=
          unrankStep_spec (selected := selected) hw hk hr
        exact (ih _ _ _ _ (hw'.trans hw) (hk'.trans hk) hr'
          (by have := hdecrease (by omega); omega)).trans heq
  simpa [partitionAt, T] using go (w + k) w k rank [] hw hk h le_rfl

private theorem getD_le_pow_len (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ 2 ^ len l := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    have he := len_le_of_mem (List.getElem_mem (l := l) (n := i) h)
    rw [len_nat] at he
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

private theorem countRow_bounds (k : ℕ) (old : List ℕ) (j : ℕ) :
    let row := (List.range j).foldl (countStep k old) []
    row.length = j ∧ ∀ a ∈ row, a ≤ 2 ^ (len old + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [List.range_succ (n := j), List.foldl_append, List.foldl_cons, List.foldl_nil]
    let row := (List.range j).foldl (countStep k old) []
    change (countStep k old row j).length = j + 1 ∧
      ∀ a ∈ countStep k old row j, a ≤ 2 ^ (len old + (j + 1))
    obtain ⟨hl, hv⟩ := ih
    change row.length = j at hl
    simp only [countStep, List.length_append, List.length_singleton, hl, true_and]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hv a ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · obtain rfl := List.mem_singleton.mp ha
      have h1 : old.getD j 0 ≤ 2 ^ (len old + j) :=
        (getD_le_pow_len old j).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (if k ≤ j then row.getD (j - k) 0 else 0) ≤ 2 ^ (len old + j) := by
        split
        · by_cases hidx : j - k < row.length
          · rw [List.getD_eq_getElem _ _ hidx]
            exact hv _ (List.getElem_mem hidx)
          · rw [List.getD_eq_default _ _ (by omega : row.length ≤ j - k)]
            exact Nat.zero_le _
        · exact Nat.zero_le _
      rw [← Nat.add_assoc, pow_succ]
      omega

private theorem countRow_prefix_len (k : ℕ) (old : List ℕ) (j : ℕ) :
    len ((List.range j).foldl (countStep k old) []) ≤
      j * (3 * (len old + j + 1) + 4) + 2 := by
  obtain ⟨hl, hv⟩ := countRow_bounds k old j
  refine (len_le_of_forall (c := 3 * (len old + j + 1) + 2) _ fun a ha => ?_).trans ?_
  · rw [len_nat]
    have he : Nat.size a ≤ len old + j + 1 :=
      Nat.size_le.mpr ((hv a ha).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    omega
  · rw [hl, Nat.add_assoc]

private theorem countRow_polyT {α : Type} [Enc α] {W k : α → ℕ} {old : α → List ℕ}
    (hW : Unary W) (hk : PolyT k) (ho : PolyT old) :
    PolyT fun x => countRow (W x) (k x) (old x) := by
  have hn := hW.add (Unary.const 1)
  obtain ⟨u, hu, _, hule⟩ := hn.len_bound
  obtain ⟨v, hv, _, hvle⟩ := ho.len_bound
  unfold countRow
  refine PolyT.foldl (PolyT.range hn) (PolyT.const []) (g := fun x row w =>
    countStep (k x) (old x) row w) ?_ ⟨fun n => u n * (3 * (v n + u n + 1) + 4) + 2, ?_, ?_⟩
  · have hk' := hk.comp (g := fun x : α × List ℕ × ℕ => x.1) (by fun_prop)
    have ho' := ho.comp (g := fun x : α × List ℕ × ℕ => x.1) (by fun_prop)
    unfold countStep
    fun_prop
  · exact (hu.mul (((PB.const 3).mul ((hv.add hu).add (PB.const 1))).add (PB.const 4))).add (PB.const 2)
  · intro x j
    rw [List.take_range]
    have h1 := countRow_prefix_len (k x) (old x) (min j (W x + 1))
    have he := hule x
    rw [len_units, List.length_replicate] at he
    change 4 * (W x + 1) + 2 ≤ u (len x) at he
    have h2 : min j (W x + 1) ≤ u (len x) := by omega
    refine h1.trans (Nat.add_le_add_right (Nat.mul_le_mul h2 ?_) _)
    have h3 := hvle x
    omega

private theorem partitionCounts_len (W K : ℕ) :
    len (partitionCounts W K) ≤ (K + 1) * ((W + 1) * (3 * (W + 1) + 4) + 4) + 2 := by
  rw [partitionCounts_eq]
  refine (len_le_of_forall (c := (W + 1) * (3 * (W + 1) + 4) + 2) _ ?_).trans ?_
  · intro row hr
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
    refine (len_le_of_forall (c := 3 * (W + 1) + 2) _ ?_).trans ?_
    · intro n hn
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
      have hw' := List.mem_range.mp hw
      have hv := ((length_partsLe_le w k).trans (p_le_two_pow w)).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) hw')
      rw [len_nat]
      have := Nat.size_le.mpr hv
      omega
    · simp only [List.length_map, List.length_range]
      rw [Nat.add_assoc (3 * (W + 1))]
  · simp only [List.length_map, List.length_range]
    rw [Nat.add_assoc ((W + 1) * (3 * (W + 1) + 4))]

/-- Building the count table is polynomial-time in the unary dimensions. -/
theorem partitionCounts_polyT {α : Type} [Enc α] {W K : α → ℕ}
    (hW : Unary W) (hK : Unary K) :
    PolyT fun x => partitionCounts (W x) (K x) := by
  obtain ⟨u, hu, _, hule⟩ := hW.len_bound
  obtain ⟨v, hv, _, hvle⟩ := hK.len_bound
  have hbase : PolyT fun x => baseRow (W x) := by
    unfold baseRow
    exact PolyT.map (by fun_prop) (PolyT.range (hW.add (Unary.const 1)))
  unfold partitionCounts
  refine PolyT.foldl (PolyT.range hK) (PolyT.cons' hbase (PolyT.const [])) ?_
    ⟨fun n => (v n + 1) * ((u n + 1) * (3 * (u n + 1) + 4) + 4) + 2, ?_, ?_⟩
  · have hr : PolyT fun q : α × List (List ℕ) × ℕ =>
        countRow (W q.1) (q.2.2 + 1) (q.2.1.getD q.2.2 []) :=
      countRow_polyT (hW.comp PolyT.id'.fst) (by fun_prop) (by fun_prop)
    exact PolyT.append PolyT.id'.snd.fst (PolyT.cons' hr (PolyT.const []))
  · have h := hu.add (PB.const 1)
    exact (((hv.add (PB.const 1)).mul
      ((h.mul (((PB.const 3).mul h).add (PB.const 4))).add (PB.const 4))).add (PB.const 2))
  · intro x j
    rw [List.take_range, ← partitionCounts]
    refine (partitionCounts_len (W x) (min j (K x))).trans ?_
    have hu' : W x ≤ u (len x) := by
      have e := hule x
      rw [len_units, List.length_replicate] at e
      omega
    have hv' : min j (K x) ≤ v (len x) := (min_le_right _ _).trans (by
      have e := hvle x
      rw [len_units, List.length_replicate] at e
      omega)
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (Nat.succ_le_succ hv')
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul (Nat.succ_le_succ hu') (by omega)

private theorem unrankStep_len (counts : List (List ℕ)) (s : UnrankState) :
    (unrankStep counts s).2.1 ≤ s.2.1 ∧
      len (unrankStep counts s) ≤ len s + (len s.2.1 + 2) := by
  obtain ⟨w, k, rank, selected⟩ := s
  simp only [unrankStep]
  split_ifs
  · exact ⟨le_rfl, Nat.le_add_right _ _⟩
  · have hk := len_nat_mono (Nat.sub_le k 1)
    simp only [len_pair]
    omega
  · have hw := len_nat_mono (Nat.sub_le w k)
    have hr := len_nat_mono (Nat.sub_le rank (countAt counts w (k - 1)))
    simp only [len_pair, len_cons]
    omega
  · have hk := len_nat_mono (Nat.sub_le k 1)
    simp only [len_pair]
    omega

private theorem unrank_fold_len (counts : List (List ℕ)) (s : UnrankState) (j : ℕ) :
    let s' := (List.range j).foldl (fun state _ => unrankStep counts state) s
    s'.2.1 ≤ s.2.1 ∧ len s' ≤ len s + j * (len s.2.1 + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ (n := j), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hk, hlen⟩ := unrankStep_len counts
      ((List.range j).foldl (fun state _ => unrankStep counts state) s)
    exact ⟨hk.trans ih.1, by rw [Nat.succ_mul]; have := len_nat_mono ih.1; omega⟩

/-- Looking up a rank takes polynomial time in the unary weight and part
bound, the size of the count table, and the bit length of the rank. -/
theorem partitionAt_polyT {α : Type} [Enc α] {counts : α → List (List ℕ)} {w k rank : α → ℕ}
    (ht : PolyT counts) (hw : Unary w) (hk : Unary k) (hr : PolyT rank) :
    PolyT fun x => partitionAt (counts x) (w x) (k x) (rank x) := by
  let init (x : α) : UnrankState := (w x, k x, rank x, [])
  have hw' := hw.poly
  have hk' := hk.poly
  have hi : PolyT init := by unfold init; fun_prop
  obtain ⟨u, hu, _, hule⟩ := (hw.add hk).len_bound
  obtain ⟨v, hv, _, hvle⟩ := hi.len_bound
  have hstep : PolyT fun p : α × UnrankState × ℕ => unrankStep (counts p.1) p.2.1 := by
    have ht' := ht.comp (g := fun p : α × UnrankState × ℕ => p.1) (by fun_prop)
    unfold unrankStep countAt
    dsimp only
    fun_prop
  have hfold : PolyT fun x => (List.range (w x + k x)).foldl
      (fun s _ => unrankStep (counts x) s) (init x) := by
    refine PolyT.foldl (PolyT.range (hw.add hk)) hi hstep
      ⟨fun n => v n + u n * (v n + 2), hv.add (hu.mul (hv.add (PB.const 2))), ?_⟩
    intro x j
    rw [List.take_range]
    refine (unrank_fold_len (counts x) (init x) _).2.trans
      (Nat.add_le_add (hvle x) (Nat.mul_le_mul ?_ ?_))
    · have e := hule x
      rw [len_units, List.length_replicate] at e
      change 4 * (w x + k x) + 2 ≤ u (len x) at e
      omega
    · apply Nat.add_le_add_right
      have h := hvle x
      change len (w x, k x, rank x, ([] : List ℕ)) ≤ v (len x) at h
      simp only [len_pair] at h
      change len (k x) ≤ v (len x)
      omega
  exact hfold.snd.snd.snd.reverse

end DLP.Space
