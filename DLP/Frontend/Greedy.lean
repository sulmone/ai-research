/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DLP.Algorithm.Context
public import ToTuring.Lib.List3

@[expose] public section

namespace DLP.Frontend
open Groundwork Groundwork.PolyT

set_option maxHeartbeats 1800000
set_option linter.unnecessarySimpa false

private theorem binarySize_le (n : ℕ) : n.size ≤ n := by
  have h := Groundwork.Prog.size_nat_le n
  rw [size_nat] at h
  omega

theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem range_map_fin {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  rw [List.ofFn_eq_map, ← finRange_val, List.map_map]
  rfl

theorem lenList_le {α : Type} [Enc α] (xs : List α) (n c : ℕ)
    (hn : xs.length ≤ n) (hc : ∀ x ∈ xs, len x ≤ c) : len xs ≤ n * (c + 2) + 2 := by
  rw [len_list]
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.mul_le_mul_right _ hn)
  clear hn
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    have hx := hc x List.mem_cons_self
    omega

def minimumBin (loads : List ℕ) : ℕ :=
  (List.range loads.length).foldl
    (fun best b => if loads.getD b 0 < loads.getD best 0 then b else best) 0

private theorem minimumFold_le (loads : List ℕ) (bins : List ℕ) (best n : ℕ)
    (hb : best ≤ n) (hs : ∀ b ∈ bins, b ≤ n) :
    bins.foldl (fun best b => if loads.getD b 0 < loads.getD best 0 then b else best) best ≤ n := by
  induction bins generalizing best with
  | nil => exact hb
  | cons b bins ih =>
    rw [List.foldl_cons]
    apply ih _ _ (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    split
    · exact hs b List.mem_cons_self
    · exact hb

private theorem minimumBin_le (loads : List ℕ) : minimumBin loads ≤ loads.length := by
  exact minimumFold_le _ _ _ _ (Nat.zero_le _) (fun b hb => (List.mem_range.mp hb).le)

@[fun_prop] theorem minimumBin_poly : PolyT minimumBin := by
  unfold minimumBin
  have hr : PolyT (fun loads : List ℕ => List.range loads.length) :=
    PolyT.range (Unary.of_length (by fun_prop))
  have hs : PolyT (fun p : List ℕ × ℕ × ℕ =>
      if p.1.getD p.2.2 0 < p.1.getD p.2.1 0 then p.2.2 else p.2.1) := by fun_prop
  refine PolyT.foldl hr (PolyT.const 0) hs
    ⟨fun n => 3*n+2, (PB.const 3).mul PB.id' |>.add (PB.const 2), ?_⟩
  intro loads k
  rw [len_nat]
  have hb := minimumFold_le loads ((List.range loads.length).take k) 0 loads.length
    (Nat.zero_le _) (fun b hb => (List.mem_range.mp (List.mem_of_mem_take hb)).le)
  have h := binarySize_le (List.foldl
    (fun best b => if loads.getD b 0 < loads.getD best 0 then b else best) 0
    ((List.range loads.length).take k))
  have hl := length_le_len loads
  dsimp only
  omega

def updateLoads (loads : List ℕ) (bin degree : ℕ) : List ℕ :=
  (List.range loads.length).map fun j => loads.getD j 0 + if bin = j then degree else 0

@[fun_prop] private theorem updateLoads_poly :
    PolyT (fun x : List ℕ × ℕ × ℕ => updateLoads x.1 x.2.1 x.2.2) := by
  unfold updateLoads
  exact PolyT.map (by fun_prop) (PolyT.range (Unary.of_length (by fun_prop)))

def assignStep (s : List ℕ × List ℕ) (ports : List Unit) : List ℕ × List ℕ :=
  let b := minimumBin s.1
  (updateLoads s.1 b ports.length, b :: s.2)

@[fun_prop] private theorem assignStep_poly :
    PolyT (fun x : (List ℕ × List ℕ) × List Unit => assignStep x.1 x.2) := by
  unfold assignStep
  fun_prop

def assignState (bins : List Unit) (degrees : List (List Unit)) : List ℕ × List ℕ :=
  degrees.foldl assignStep (bins.map (fun _ => 0), [])

private theorem assignState_bounds (bins : List Unit) (degrees : List (List Unit)) :
    let s := assignState bins degrees
    s.1.length = bins.length ∧ s.2.length = degrees.length ∧
      (∀ x ∈ s.1, x ≤ (degrees.map List.length).sum) ∧ (∀ x ∈ s.2, x ≤ bins.length) := by
  induction degrees using List.reverseRecOn with
  | nil => simp [assignState]
  | append_singleton degrees d ih =>
    have hstep : assignState bins (degrees ++ [d]) = assignStep (assignState bins degrees) d := by
      simp [assignState]
    rw [hstep]
    rcases ih with ⟨hl, ha, hs, hb⟩
    refine ⟨by simp [assignStep, updateLoads, hl], by simp [assignStep, ha], ?_, ?_⟩
    · intro n hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
      have hj' := List.mem_range.mp hj
      have hmem : (assignState bins degrees).1.getD j 0 ∈ (assignState bins degrees).1 := by
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem _
      have h := hs _ hmem
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      split <;> omega
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact (minimumBin_le _).trans_eq hl
      · exact hb _ hn

private theorem sum_lengths_le_len (rows : List (List Unit)) :
    (rows.map List.length).sum ≤ len rows := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [len_cons, List.map_cons, List.sum_cons]
    have h := length_le_len r
    omega

@[fun_prop] theorem assignState_poly :
    PolyT (fun x : List Unit × List (List Unit) => assignState x.1 x.2) := by
  unfold assignState
  refine PolyT.foldl (g := fun _ s ports => assignStep s ports) (by fun_prop) (by fun_prop) (by fun_prop)
    ⟨fun n => 2*n*(3*n+4)+6, ?_, ?_⟩
  · exact (((PB.const 2).mul PB.id').mul (((PB.const 3).mul PB.id').add (PB.const 4))).add (PB.const 6)
  · rintro ⟨bins, degrees⟩ k
    change len (assignState bins (degrees.take k)) ≤ _
    obtain ⟨hload, hassign, hn, hb⟩ := assignState_bounds bins (degrees.take k)
    let n := len (bins, degrees)
    have hbins : bins.length ≤ n := by
      have := length_le_len bins
      simp only [n, len_pair]
      omega
    have hlen : len degrees ≤ n := by
      change len degrees ≤ len (bins, degrees)
      rw [len_pair]
      omega
    have htake : (degrees.take k).length ≤ degrees.length := by simp
    have hrows : (degrees.take k).length ≤ n := htake.trans ((length_le_len degrees).trans hlen)
    have hsum : ((degrees.take k).map List.length).sum ≤ n :=
      (sum_lengths_le_len _).trans ((by
        have ha := len_append (degrees.take k) (degrees.drop k)
        rw [List.take_append_drop] at ha
        have hl := two_le_len_list (degrees.drop k)
        omega : len (degrees.take k) ≤ len degrees).trans hlen)
    have lbound := lenList_le _ n (3*n+2) (hload.trans_le hbins) (fun a ha => by
      rw [len_nat]
      have := (binarySize_le a).trans ((hn a ha).trans hsum)
      omega)
    have abound := lenList_le _ n (3*n+2) (hassign.trans_le hrows) (fun a ha => by
      rw [len_nat]
      have := (binarySize_le a).trans ((hb a ha).trans hbins)
      omega)
    change len (assignState bins (degrees.take k)) ≤ 2*n*(3*n+4)+6
    rw [← (Prod.mk.eta (p := assignState bins (degrees.take k))), len_pair]
    rw [Nat.mul_assoc, Nat.two_mul]
    simp only [show 3*n+2+2 = 3*n+4 by omega] at lbound abound
    omega

def assign (bins : List Unit) (degrees : List (List Unit)) : List ℕ :=
  (assignState bins degrees).2.reverse

@[fun_prop] theorem assign_poly : PolyT (fun x : List Unit × List (List Unit) => assign x.1 x.2) := by
  unfold assign
  fun_prop

private theorem choose_fold {g : ℕ} (load : Fin g → ℕ) (loads : List ℕ)
    (h : ∀ b, loads.getD b.val 0 = load b) (best : Fin g) (bs : List (Fin g)) :
    (bs.map Fin.val).foldl (fun best b => if loads.getD b 0 < loads.getD best 0 then b else best) best.val =
      (DLP.Greedy.choose load best bs).val := by
  induction bs generalizing best with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldl_cons, DLP.Greedy.choose, h]
    split <;> apply ih

private theorem assignState_eq {g n : ℕ} (hg : 0 < g) (degree : Fin n → List Unit) :
    assignState (List.replicate g ()) (List.ofFn degree) =
      (List.ofFn (DLP.Greedy.state hg fun i => (degree i).length).2,
        (List.ofFn fun i => (DLP.Greedy.pack hg (fun j => (degree j).length) i).val).reverse) := by
  induction n with
  | zero => simp [assignState, DLP.Greedy.state, ← List.ofFn_const, Function.comp_def]
  | succ n ih =>
    let d := fun i : Fin n => degree i.castSucc
    let old := DLP.Greedy.state hg (fun i => (d i).length)
    let next := DLP.Greedy.choose old.2 ⟨0,hg⟩ (List.finRange g)
    have hk : minimumBin (List.ofFn old.2) = next.val := by
      unfold minimumBin
      rw [List.length_ofFn, ← finRange_val]
      apply choose_fold old.2 (List.ofFn old.2) _ ⟨0,hg⟩
      intro b
      rw [List.getD_eq_getElem _ _ (by simpa using b.isLt), List.getElem_ofFn]
    have hstep :
        assignState (List.replicate g ()) (List.ofFn degree) =
          assignStep (assignState (List.replicate g ()) (List.ofFn d)) (degree (Fin.last n)) := by
      rw [List.ofFn_succ_last (f := degree)]
      simp only [assignState, List.foldl_append, List.foldl_cons, List.foldl_nil, d]
    rw [hstep, ih d]
    change (updateLoads (List.ofFn old.2) (minimumBin (List.ofFn old.2)) _,
      minimumBin (List.ofFn old.2) :: _) = _
    rw [hk]
    apply Prod.ext
    · simp only [updateLoads, List.length_ofFn, range_map_fin]
      apply congrArg List.ofFn
      funext j
      rw [List.getD_eq_getElem _ _ (by simpa using j.isLt), List.getElem_ofFn]
      simp only [DLP.Greedy.state, Fin.ext_iff, old, next, d]
    · simp only [DLP.Greedy.pack, DLP.Greedy.state, List.ofFn_succ_last, List.reverse_append,
        List.reverse_singleton, Fin.lastCases_castSucc, Fin.lastCases_last, List.singleton_append]
      rfl

theorem assign_eq {g n : ℕ} (hg : 0 < g) (degree : Fin n → List Unit) :
    assign (List.replicate g ()) (List.ofFn degree) =
      List.ofFn fun i => (DLP.Greedy.pack hg (fun j => (degree j).length) i).val := by
  simp [assign, assignState_eq hg degree]

end DLP.Frontend
