module

public import DLP.Space.Coefficient
public import ClauseBound.Boson.Basic
public import GeneralPieces.Ring.Bits
public import ToTuring.Poly.Range

@[expose] public section

namespace DLP.Space

open Finset Groundwork

/-- Enumerate a rectangular grid with one binary counter. The first coordinate is
the least significant digit, and each digit has its own radix. -/
def gridPoint : {n : ℕ} → (Fin n → ℕ) → ℕ → Fin n → ℕ
  | 0, _, _ => Fin.elim0
  | n + 1, d, j => Fin.cons (j % (d 0 + 1)) (gridPoint (n := n) (Fin.tail d) (j / (d 0 + 1)))

def gridIndex : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, d, x => x 0 + (d 0 + 1) * gridIndex (n := n) (Fin.tail d) (Fin.tail x)

def gridCount {n : ℕ} (d : Fin n → ℕ) : ℕ := ∏ i, (d i + 1)

private theorem gridCount_succ {n : ℕ} (d : Fin (n + 1) → ℕ) :
    gridCount d = (d 0 + 1) * gridCount (Fin.tail d) := Fin.prod_univ_succ _

theorem gridPoint_le {n : ℕ} (d : Fin n → ℕ) (j : ℕ) :
    ∀ i, gridPoint d j i ≤ d i := by
  induction n generalizing j with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos _))
    · exact ih (Fin.tail d) (j / (d 0 + 1)) i

private theorem gridIndex_point {n : ℕ} (d : Fin n → ℕ) (j : ℕ)
    (hj : j < gridCount d) : gridIndex d (gridPoint d j) = j := by
  induction n generalizing j with
  | zero =>
    simpa [gridCount, gridIndex] using (show 0 = j by
      have : j < 1 := by simpa [gridCount] using hj
      omega)
  | succ n ih =>
    rw [gridCount_succ, mul_comm] at hj
    have hq : j / (d 0 + 1) < gridCount (Fin.tail d) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hj
    simp only [gridIndex, gridPoint, Fin.cons_zero, Fin.tail_cons, ih (Fin.tail d) _ hq]
    exact Nat.mod_add_div j (d 0 + 1)

theorem gridIndex_lt {n : ℕ} (d x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ d i) : gridIndex d x < gridCount d := by
  induction n with
  | zero => simp [gridCount, gridIndex]
  | succ n ih =>
    rw [gridIndex, gridCount_succ]
    have ht : gridIndex (Fin.tail d) (Fin.tail x) + 1 ≤ gridCount (Fin.tail d) :=
      ih (Fin.tail d) (Fin.tail x) fun i => hx i.succ
    have h := Nat.mul_le_mul_left (d 0 + 1) ht
    rw [Nat.mul_add, mul_one] at h
    have := hx 0
    omega

theorem gridPoint_index {n : ℕ} (d x : Fin n → ℕ)
    (hx : ∀ i, x i ≤ d i) : gridPoint d (gridIndex d x) = x := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have h0 : x 0 < d 0 + 1 := Nat.lt_succ_of_le (hx 0)
    have hdiv : (x 0 + (d 0 + 1) * gridIndex (Fin.tail d) (Fin.tail x)) / (d 0 + 1) =
        gridIndex (Fin.tail d) (Fin.tail x) := by
      rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt h0, zero_add]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [gridPoint, gridIndex, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · simp only [gridPoint, gridIndex, Fin.cons_succ, hdiv,
        ih (Fin.tail d) (Fin.tail x) (fun i => hx i.succ), Fin.tail]

theorem sum_gridPoint {n : ℕ} {R : Type} [AddCommMonoid R] (d : Fin n → ℕ)
    (f : (Fin n → ℕ) → R) :
    ∑ j ∈ range (gridCount d), f (gridPoint d j) = ∑ x ∈ differenceGrid d, f x := by
  have mem_grid {x : Fin n → ℕ} : x ∈ differenceGrid d ↔ ∀ i, x i ≤ d i := by
    simp [differenceGrid, Fintype.mem_piFinset]
  refine Finset.sum_bij (fun j _ => gridPoint d j) (fun j hj => mem_grid.mpr (gridPoint_le d j))
    ?_ ?_ (fun _ _ => rfl)
  · intro j hj k hk he
    simpa [gridIndex_point d j (mem_range.mp hj), gridIndex_point d k (mem_range.mp hk)]
      using congrArg (gridIndex d) he
  · intro x hx
    have hx' := mem_grid.mp hx
    exact ⟨gridIndex d x, mem_range.mpr (gridIndex_lt d x hx'), gridPoint_index d x hx'⟩

private noncomputable def subpartitionPoint (T : Multiset ℕ)
    (x : {j // j ∈ T.toFinset} → ℕ) : Multiset ℕ :=
  ((Finsupp.equivFunOnFinite.symm x).embDomain (Function.Embedding.subtype _)).toMultiset

private theorem subpartitionPoint_count (T : Multiset ℕ)
    (x : {j // j ∈ T.toFinset} → ℕ) (j : ℕ) :
    (subpartitionPoint T x).count j = if hj : j ∈ T.toFinset then x ⟨j, hj⟩ else 0 := by
  classical
  unfold subpartitionPoint
  rw [Finsupp.count_toMultiset]
  split
  · rename_i hj
    exact Finsupp.embDomain_apply_self (Function.Embedding.subtype _) _ ⟨j, hj⟩
  · rename_i hj
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by
      rintro ⟨⟨k, hk⟩, rfl⟩
      exact hj hk)

/-- A grid bounded by the multiplicities in a partition has no more points than
the number of partitions of weights up to that partition's weight. -/
theorem partition_grid_card_le (T : Multiset ℕ) (hT : 0 ∉ T) :
    (differenceGrid (fun j : {j // j ∈ T.toFinset} => T.count j.val)).card ≤
      ∑ w ∈ range (T.sum + 1), Partitions.p w := by
  classical
  let G := differenceGrid (fun j : {j // j ∈ T.toFinset} => T.count j.val)
  let S := (range (T.sum + 1)).biUnion ClauseBound.Boson.P
  have hcard : G.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (subpartitionPoint T)
    · intro x hx
      have hsub : subpartitionPoint T x ≤ T := Multiset.le_iff_count.mpr fun j => by
        rw [subpartitionPoint_count]
        split
        · rename_i hj
          exact Nat.lt_succ_iff.mp (mem_range.mp
            (Fintype.mem_piFinset.mp hx ⟨j, hj⟩))
        · exact Nat.zero_le _
      have hs : (subpartitionPoint T x).sum ≤ T.sum := by
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hsub
        calc
          _ ≤ (subpartitionPoint T x).sum + u.sum := Nat.le_add_right _ _
          _ = T.sum := (Multiset.sum_add ..).symm.trans (congrArg Multiset.sum hu.symm)
      exact Finset.mem_biUnion.mpr ⟨_, mem_range.mpr (Nat.lt_succ_of_le hs),
        ClauseBound.Boson.mem_P.mpr ⟨rfl, fun h => hT (Multiset.mem_of_le hsub h)⟩⟩
    · intro x _ y _ he
      funext j
      have h := congrArg (Multiset.count j.val) he
      simpa only [subpartitionPoint_count, j.property, ↓reduceDIte] using h
  refine hcard.trans ?_
  simpa only [ClauseBound.Boson.card_P] using
    (Finset.card_biUnion_le (s := range (T.sum + 1)) (t := ClauseBound.Boson.P))

/-- Allowable multiplicities on the positive and negative halves of a signed-mode grid. -/
def signedCaps (S T : Multiset ℕ) : ({j // j ∈ S.toFinset} ⊕ {j // j ∈ T.toFinset}) → ℕ :=
  Sum.elim (fun j => S.count j.val) (fun j => T.count j.val)

/-- Every subgrid of the positive and negative multiplicities needed in (47) has a
single-exponential point count at the Appendix B partition width. -/
theorem signedGrid_halfPieces_time :
    ∃ c : ℕ, ∀ (lam : ℕ), 1 ≤ lam → ∀ (S T : Multiset ℕ), 0 ∉ S → 0 ∉ T →
      S.sum ≤ 4 * AppHalfPieces.hOf lam → T.sum ≤ 4 * AppHalfPieces.hOf lam →
      ∀ d : ({j // j ∈ S.toFinset} ⊕ {j // j ∈ T.toFinset}) → ℕ,
        (∀ i, d i ≤ signedCaps S T i) → (differenceGrid d).card ≤ 2 ^ (c * lam) := by
  obtain ⟨B, C, hB⟩ := ClauseBound.Part.exists_bounds
  obtain ⟨c, hc⟩ := GeneralPieces.Bits.exists_Delta_le hB
  refine ⟨2 * c, fun lam hlam S T hS hT hSm hTm d hd => ?_⟩
  have hmax : (∑ w ∈ range (4 * AppHalfPieces.hOf lam + 1), Partitions.p w) ≤ 2 ^ (c * lam) :=
    hc lam hlam
  have each (A : Multiset ℕ) (hA : 0 ∉ A) (hw : A.sum ≤ 4 * AppHalfPieces.hOf lam) :
      (differenceGrid (fun j : {j // j ∈ A.toFinset} => A.count j.val)).card ≤ 2 ^ (c * lam) := by
    refine (partition_grid_card_le A hA).trans (le_trans ?_ hmax)
    exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hw))
  calc
    _ ≤ (differenceGrid (signedCaps S T)).card := by
      rw [differenceGrid_card, differenceGrid_card]
      exact prod_le_prod fun i _ => Nat.succ_le_succ (hd i)
    _ = (differenceGrid (fun j : {j // j ∈ S.toFinset} => S.count j.val)).card *
        (differenceGrid (fun j : {j // j ∈ T.toFinset} => T.count j.val)).card := by
      simp [differenceGrid_card, Fintype.prod_sum_type, signedCaps]
    _ ≤ 2 ^ (c * lam) * 2 ^ (c * lam) := Nat.mul_le_mul (each S hS hSm) (each T hT hTm)
    _ = _ := by rw [← pow_add]; congr 1; ring

/-- Sum the grid terms with the ETH binary counter and an integer accumulator. -/
def gridSumMachine {α : Type} [HasSize α] (dim : α → ℕ)
    (d : (a : α) → Fin (dim a) → ℕ) (term : (a : α) → (Fin (dim a) → ℕ) → ℤ) :
    Stepped α ℤ :=
  Stepped.sumRange (fun a => gridCount (d a))
    (Stepped.ofFun fun p => term p.1 (gridPoint (d p.1) p.2))

theorem gridSumMachine_runs {α : Type} [HasSize α] (dim : α → ℕ)
    (d : (a : α) → Fin (dim a) → ℕ) (term : (a : α) → (Fin (dim a) → ℕ) → ℤ)
    (a : α) (V : ℕ) (hV : ∀ x ∈ differenceGrid (d a), (term a x).natAbs ≤ V) :
    (gridSumMachine dim d term).Runs a (2 * gridCount (d a))
      (2 * (size a + size (gridCount (d a))) + size (gridCount (d a) * V) + size V + 2)
      (∑ x ∈ differenceGrid (d a), term a x) := by
  have hpoint {j : ℕ} : gridPoint (d a) j ∈ differenceGrid (d a) := by
    simpa [differenceGrid, Fintype.mem_piFinset, Nat.lt_succ_iff] using
      gridPoint_le (d a) j
  have hpointSize (j : ℕ) : size (term a (gridPoint (d a) j)) ≤ size V := by
    exact Nat.succ_le_succ (Nat.size_le_size (hV _ hpoint))
  let S := size a + size (gridCount (d a)) + size V + 1
  have step (j : ℕ) (hj : j < gridCount (d a)) :
      (Stepped.ofFun fun (p : α × ℕ) => term p.1 (gridPoint (d p.1) p.2)).Runs
        (a, j) 1 S (term a (gridPoint (d a) j)) := by
    apply (Stepped.ofFun_runs _ (a, j)).mono le_rfl
    have h : size j ≤ size (gridCount (d a)) :=
      Nat.succ_le_succ (Nat.size_le_size hj.le)
    have hv := hpointSize j
    change max (size a + size j) (size (term a (gridPoint (d a) j))) + 1 ≤ S
    change _ ≤ size a + size (gridCount (d a)) + size V + 1
    omega
  have hr := Stepped.sumRange_runs (N := fun a => gridCount (d a))
    (M := Stepped.ofFun fun (p : α × ℕ) => term p.1 (gridPoint (d p.1) p.2))
    (a := a) (fun _ => 1) (fun j => term a (gridPoint (d a) j)) V S step (fun _ _ => hV _ hpoint)
  have htime : (∑ _ ∈ range (gridCount (d a)), (1 + 1 : ℕ)) = 2 * gridCount (d a) := by
    simp [mul_comm]
  rw [htime, sum_gridPoint] at hr
  exact hr.mono le_rfl (by
    change size a + size (gridCount (d a)) + (size (gridCount (d a) * V) +
      (size a + size (gridCount (d a)) + size V + 1)) + 1 ≤ _
    omega)

end DLP.Space
