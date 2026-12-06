module

public import DLP.Space.ModeEvaluator

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Groundwork Groundwork.Prog Finset ClauseBound.Inst.Rec

private theorem modeAt_polyT : PolyT fun p : ℕ × ℕ => modeAt p.1 p.2 := by
  have hpos : PolyT fun p : ℕ × ℕ => (p.2 : ℤ) + 1 :=
    (PolyT.natCast PolyT.id'.snd).addZ (PolyT.const 1)
  have hneg : PolyT fun p : ℕ × ℕ => -((p.2 - p.1 : ℕ) : ℤ) - 1 :=
    ((PolyT.natCast (PolyT.id'.snd.sub PolyT.id'.fst)).negZ).subZ (PolyT.const 1)
  unfold modeAt
  exact PolyT.ite' (PolyT.decide_lt PolyT.id'.snd PolyT.id'.fst) hpos hneg

private theorem modeWindow_polyT {α : Type} [Enc α] {M : α → ℕ}
    (hM : Unary M) : PolyT fun x => modeWindow (M x) := by
  have h1 : PolyT fun p : α × ℕ => M p.1 := PolyT.comp hM.poly PolyT.id'.fst
  have hf : PolyT fun p : α × ℕ => (M p.1, p.2) := PolyT.prodMk h1 PolyT.id'.snd
  have hstep := PolyT.comp (f := fun p : ℕ × ℕ => modeAt p.1 p.2)
    (g := fun p : α × ℕ => (M p.1, p.2)) modeAt_polyT hf
  have hr : PolyT fun x : α => List.range (2 * M x) :=
    (PolyT.range (hM.add hM)).congr (fun _ => by rw [two_mul])
  change PolyT fun x : α => (List.range (2 * M x)).map (modeAt (M x))
  exact PolyT.map hstep hr

private theorem window_unary : Unary fun a : ModeInput => a.1.length :=
  Unary.of_length PolyT.id'.fst

theorem modeBounds_polyT : PolyT modeBounds := by
  unfold modeBounds
  exact PolyT.map (by fun_prop) (modeWindow_polyT window_unary)

theorem modeRows_polyT : PolyT modeRows := by
  unfold modeRows
  refine PolyT.map ?_ (by fun_prop)
  refine PolyT.map (l := fun p : ModeInput × ℕ => modeWindow p.1.1.length) ?_
    (modeWindow_polyT (window_unary.comp PolyT.id'.fst))
  let X := (ModeInput × ℕ) × ℤ
  have hM : Unary fun p : X => p.1.1.1.length := window_unary.comp PolyT.id'.fst.fst
  have hmin : Unary fun p : X => min p.1.2 p.1.1.1.length :=
    unary_min_right PolyT.id'.fst.snd hM
  have hs : Unary fun p : X => min p.1.2 p.1.1.1.length - 1 :=
    hmin.of_le (by have := hmin.poly; fun_prop) (fun _ => Nat.sub_le _ _)
  exact chooseZ_polyT (by fun_prop) hs

theorem modePowers_polyT : PolyT fun p : ModeInput × ℕ => modePowers p.1 p.2 :=
  gridDigits_polyT.comp (PolyT.prodMk (modeBounds_polyT.comp PolyT.id'.fst) PolyT.id'.snd)

private theorem modePowers_le (a : ModeInput) (index i : ℕ) :
    (modePowers a index).getD i 0 ≤ a.2.2.2.1.length + a.2.2.2.2.length := by
  unfold modePowers
  by_cases h : i < (modeBounds a).length
  · rw [gridDigits_getD _ _ ⟨i, h⟩]
    refine (gridPoint_le (fun k : Fin (modeBounds a).length => (modeBounds a).getD k.val 0)
      index ⟨i, h⟩).trans ?_
    unfold modeBounds at *
    simp only [List.length_map, modeWindow, List.length_range] at h
    simp only [modeWindow, List.map_map, Function.comp_def]
    rw [ClauseBound.Inst.Half.getD_map_range _ _ h]
    split
    · exact List.count_le_length.trans (Nat.le_add_left _ _)
    · exact List.count_le_length.trans (Nat.le_add_right _ _)
  · rw [List.getD_eq_default _ _ (by rw [gridDigits_length]; omega)]
    exact Nat.zero_le _

private theorem modePowers_getD_unary :
    Unary fun p : (ModeInput × ℕ) × ℕ => (modePowers p.1.1 p.1.2).getD p.2 0 := by
  have h := (Unary.of_length (w := fun p : (ModeInput × ℕ) × ℕ => p.1.1.2.2.2.1)
    (by fun_prop)).add (Unary.of_length (w := fun p : (ModeInput × ℕ) × ℕ =>
      p.1.1.2.2.2.2) (by fun_prop))
  refine h.of_le (PolyT.getD (modePowers_polyT.comp PolyT.id'.fst) PolyT.id'.snd
    (PolyT.const 0)) (fun p => modePowers_le p.1.1 p.1.2 p.2)

theorem modeTuple_polyT : PolyT fun p : ModeInput × ℕ => modeTuple p.1 p.2 := by
  have hM : Unary (fun p : ModeInput × ℕ => p.1.1.length) :=
    window_unary.comp (h := fun p : ModeInput × ℕ => p.1) (PolyT.id'.fst)
  have hin : PolyT fun p : (ModeInput × ℕ) × ℕ => (p.1.1.1.length, p.2) := by fun_prop
  have hm := PolyT.comp (f := fun p : ℕ × ℕ => modeAt p.1 p.2)
    (g := fun p : (ModeInput × ℕ) × ℕ => (p.1.1.1.length, p.2)) modeAt_polyT hin
  have ht : PolyT fun p : (ModeInput × ℕ) × ℕ =>
      (List.replicate ((modePowers p.1.1 p.1.2).getD p.2 0) ()).map
      (fun _ => modeAt p.1.1.1.length p.2) :=
    PolyT.map (PolyT.comp hm (PolyT.id'.fst (α := (((ModeInput × ℕ) × ℕ) × Unit))))
      modePowers_getD_unary
  have hr : PolyT fun p : (ModeInput × ℕ) × ℕ =>
      List.replicate ((modePowers p.1.1 p.1.2).getD p.2 0) (modeAt p.1.1.1.length p.2) :=
    ht.congr (fun _ => by rw [List.map_replicate])
  have hRange : PolyT fun p : ModeInput × ℕ => List.range (2 * p.1.1.length) :=
    (PolyT.range (hM.add hM)).congr (fun _ => by rw [two_mul])
  exact PolyT.flatMap hr hRange

private theorem normalList_poly_aux (ks : List ℤ) (source : List ℕ) :
    let n := len (source, ks)
    ∀ (l : List ℤ), (∀ k ∈ l, len k ≤ n) →
      let out := l.foldl (fun s k => eraseDerivative k s) (1, source)
      len out.2 ≤ len source ∧ out.1.natAbs ≤ 2 ^ ((2 * n) * l.length) := by
  intro n l
  have hsource : len source ≤ n := by simp only [n, len_pair]; omega
  have hdel (a : ℕ) (s : List ℕ) : len (s.erase a) ≤ len s := by
    induction s with
    | nil => rfl
    | cons b bs ih =>
      by_cases h : b = a
      · subst b
        rw [List.erase_cons_head, len_cons]
        omega
      · rw [List.erase_cons_tail (fun e => h (beq_iff_eq.mp e)), len_cons, len_cons]
        omega
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l k ih =>
    intro h
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    let out := l.foldl (fun s k => eraseDerivative k s) (1, source)
    obtain ⟨hl, hb⟩ := ih (fun j hj => h j (List.mem_append_left _ hj))
    change len (eraseDerivative k out).2 ≤ len source ∧
      (eraseDerivative k out).1.natAbs ≤ 2 ^ ((2 * n) * (l.length + 1))
    refine ⟨(hdel _ _).trans hl, ?_⟩
    have hk := h k (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [len_int] at hk
    have h1 : k.natAbs ≤ 2 ^ n := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : out.2.count k.natAbs ≤ 2 ^ n :=
      List.count_le_length.trans ((length_le_len _).trans (hl.trans (hsource.trans Nat.lt_two_pow_self.le)))
    simp only [eraseDerivative, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_add, Nat.mul_one, pow_add]
    have h12 : k.natAbs * out.2.count k.natAbs ≤ 2 ^ (2 * n) := by
      rw [two_mul n, pow_add]
      exact Nat.mul_le_mul h1 h2
    exact Nat.mul_le_mul hb h12

private theorem derivativeList_polyT : PolyT fun p : List ℕ × List ℤ => derivativeList p.1 p.2 := by
  have h : PolyT fun p : List ℕ × List ℤ => p.2.reverse.foldl
      (fun s k => eraseDerivative k s) (1, p.1) := by
    refine PolyT.foldl (by fun_prop) (by fun_prop) (g := fun _ s k => eraseDerivative k s) ?_
      ⟨fun n => 3 * (2 * n * n + 1) + n + 7, ?_, ?_⟩
    · unfold eraseDerivative
      fun_prop
    · exact (((PB.const 3).mul ((((PB.const 2).mul PB.id').mul PB.id').add
        (PB.const 1))).add PB.id').add (PB.const 7)
    · intro p j
      let l := p.2.reverse.take j
      obtain ⟨hl, hb⟩ := normalList_poly_aux p.2 p.1 l (fun k hk => by
        have he := len_le_of_mem ((List.mem_reverse.mp (List.mem_of_mem_take hk)) : k ∈ p.2)
        simp only [len_pair]
        omega)
      have hn : l.length ≤ len p := by
        have he : l.length ≤ p.2.length := by
          simp only [l, List.length_take, List.length_reverse]
          exact min_le_right _ _
        exact he.trans ((length_le_len _).trans
          (show len p.2 ≤ len p by cases p; simp only [len_pair]; omega))
      have hbits : (l.foldl (fun s k => eraseDerivative k s) (1, p.1)).1.natAbs.size ≤
          2 * len p * len p + 1 := Nat.size_le.mpr (hb.trans_lt
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hn))))
      change len (l.foldl (fun s k => eraseDerivative k s) (1, p.1)) ≤ _
      rw [len_pair, len_int]
      change _ ≤ 3 * (2 * len p * len p + 1) + len p + 7
      have hlen : len p.1 ≤ len p := by cases p; simp only [len_pair]; omega
      omega
  unfold derivativeList
  exact h.congr fun _ => by rw [List.foldl_reverse]

private theorem normalList_polyT :
    PolyT fun p : List ℕ × List ℕ × List ℤ => normalList p.1 p.2.1 p.2.2 := by
  let T := List ℕ × List ℕ × List ℤ
  have hderiv := derivativeList_polyT.comp
    (g := fun p : T => (p.2.1, p.2.2.filter (0 < ·))) (by fun_prop)
  have hsame : PolyT fun p : List ℕ × List ℕ => samePartition p.1 p.2 := by
    unfold samePartition
    exact PolyT.all (by fun_prop) (by fun_prop)
  unfold normalList
  dsimp only
  fun_prop

theorem modeAction_polyT : PolyT fun p : ModeInput × ℕ => modeAction p.1 p.2 := by
  have htuple := modeTuple_polyT
  have hnormal := normalList_polyT.comp (g := fun p : ModeInput × ℕ =>
    (p.1.2.2.2.1, p.1.2.2.2.2, modeTuple p.1 p.2)) (by fun_prop)
  unfold modeAction
  dsimp only
  fun_prop

theorem homogeneousCoefficient_poly : Nonempty (IsPolyT homogeneousCoefficient) := by
  obtain ⟨hc⟩ := coefficientMachine_poly
  let : IsPolyT (Stepped.const (α := DifferenceInput) (0 : ℤ)) := IsPolyT.ofFun (PolyT.const 0)
  exact ⟨IsPolyT.ite (by fun_prop)⟩

theorem modeCoefficientInput_polyT : PolyT (fun q : ModeInput × ℕ =>
    encodeCoefficient (modePowers q.1 q.2) (modeRows q.1)) :=
  encodeCoefficient_polyT modePowers_polyT (modeRows_polyT.comp PolyT.id'.fst)
    modePowers_getD_unary

theorem modeGridTerm_poly : Nonempty (IsPolyT modeGridTerm) := by
  obtain ⟨hc⟩ := homogeneousCoefficient_poly
  let : IsPolyT (Stepped.mapIn _ homogeneousCoefficient) := IsPolyT.mapIn modeCoefficientInput_polyT
  let hAct := modeAction_polyT.comp (g := fun q : (ModeInput × ℕ) × ℤ => (q.1.1, q.1.2))
    (by fun_prop)
  let : IsPolyT (Stepped.ofFun fun q : (ModeInput × ℕ) × ℤ => q.2 * modeAction q.1.1 q.1.2) :=
    IsPolyT.ofFun (by fun_prop)
  exact ⟨IsPolyT.bind⟩

theorem modeMachine_poly : Nonempty (IsPolyT modeMachine) := by
  obtain ⟨h⟩ := modeGridTerm_poly
  exact ⟨IsPolyT.sumRange (gridRadix_polyT.comp modeBounds_polyT)⟩

end DLP.Space
