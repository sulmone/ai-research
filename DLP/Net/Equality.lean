module

public import DLP.Net.Wiring

@[expose] public section

namespace DLP.Net.NetGraph

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

def fanout (G : NetGraph E) (e : E) : ℕ :=
  Fintype.card {p : G.Port // G.label p = e}

def occurrences (G : NetGraph E) (e : E) :
    {p : G.Port // G.label p = e} ≃ Fin (G.fanout e) :=
  Fintype.equivFin _

/-- Supplied port order replaces choice-based occurrence numbering when building executable graphs. -/
abbrev OccurrenceOrder (G : NetGraph E) :=
  (e : E) → {p : G.Port // G.label p = e} ≃ Fin (G.fanout e)

abbrev CopyEdge (G : NetGraph E) := Σ e : E, Fin (1 + 2 * (G.fanout e - 1))
abbrev Fork (G : NetGraph E) := Σ e : E, Fin (G.fanout e - 1)
abbrev Cap (G : NetGraph E) := Σ e : E, Fin (1 + if G.fanout e = 0 then 1 else 0)

def rootEdge (G : NetGraph E) (e : E) : G.CopyEdge := ⟨e, ⟨0, by omega⟩⟩

def forkIn {G : NetGraph E} (s : G.Fork) : G.CopyEdge :=
  ⟨s.1, ⟨s.2.val, by have := s.2.isLt; omega⟩⟩

def forkLeft {G : NetGraph E} (s : G.Fork) : G.CopyEdge :=
  ⟨s.1, ⟨2 * s.2.val + 1, by have := s.2.isLt; omega⟩⟩

def forkRight {G : NetGraph E} (s : G.Fork) : G.CopyEdge :=
  ⟨s.1, ⟨2 * s.2.val + 2, by have := s.2.isLt; omega⟩⟩

def leafEdge (G : NetGraph E) (e : E) (i : Fin (G.fanout e)) : G.CopyEdge :=
  ⟨e, ⟨G.fanout e - 1 + i.val, by have := i.isLt; omega⟩⟩

def portEdge (G : NetGraph E) (o : G.OccurrenceOrder) (p : G.Port) : G.CopyEdge :=
  G.leafEdge (G.label p) (o (G.label p) ⟨p, rfl⟩)

omit [Fintype E] in
@[simp] theorem portEdge_first (G : NetGraph E) (o : G.OccurrenceOrder) (p : G.Port) :
    (G.portEdge o p).1 = G.label p := rfl

omit [Fintype E] in
theorem portEdge_occurrence (G : NetGraph E) (o : G.OccurrenceOrder) (e : E) (i : Fin (G.fanout e)) :
    G.portEdge o ((o e).symm i).val = G.leafEdge e i := by
  cases h : (o e).symm i with
  | mk p hp =>
    have hi : (o e) ⟨p, hp⟩ = i := by
      rw [← h]
      exact (o e).apply_symm_apply i
    subst e
    rw [← hi]
    rfl

/-- Complete binary equality trees in heap order. Each old port receives its
own leaf. A unit unary tensor terminates each root. If no port originally used
a variable, a second unit tensor terminates its wire and preserves its factor
of two in the contraction. -/
@[reducible] def split (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) : NetGraph G.CopyEdge where
  Vertex := G.Vertex ⊕ (G.Fork ⊕ G.Cap)
  arity
    | .inl v => G.arity v
    | .inr (.inl _) => 3
    | .inr (.inr _) => 1
  port
    | .inl v, i => G.portEdge o ⟨v, i⟩
    | .inr (.inl s), i => ![forkIn s, forkLeft s, forkRight s] i
    | .inr (.inr e), _ => G.rootEdge e.1
  tensor
    | .inl v, x => G.tensor v x
    | .inr (.inl _), x => ind (x 0 = x 1 ∧ x 0 = x 2)
    | .inr (.inr _), _ => 1

omit [Fintype E] in
/-- The heap leaves lie on two successive levels. -/
theorem leaf_balanced (G : NetGraph E) (e : E) (i : Fin (G.fanout e)) :
    Nat.log2 (G.fanout e) ≤ Nat.log2 ((G.leafEdge e i).2.val + 1) ∧
      Nat.log2 ((G.leafEdge e i).2.val + 1) ≤ Nat.log2 (G.fanout e) + 1 := by
  have hi := i.isLt
  change Nat.log2 (G.fanout e) ≤ Nat.log2 (G.fanout e - 1 + i.val + 1) ∧
    Nat.log2 (G.fanout e - 1 + i.val + 1) ≤ Nat.log2 (G.fanout e) + 1
  constructor
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  · rw [← Nat.log2_two_mul (by omega : G.fanout e ≠ 0)]
    exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))

omit [Fintype E] in
/-- Heap indices measure actual depth: each child increases the level by one. -/
theorem fork_depth {G : NetGraph E} (s : G.Fork) :
    Nat.log2 ((forkLeft s).2.val + 1) = Nat.log2 ((forkIn s).2.val + 1) + 1 ∧
      Nat.log2 ((forkRight s).2.val + 1) = Nat.log2 ((forkIn s).2.val + 1) + 1 := by
  let n := s.2.val + 1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h₁ : 2 * s.2.val + 1 + 1 = 2 * n := by dsimp [n]; omega
  change Nat.log2 (2 * s.2.val + 1 + 1) = Nat.log2 n + 1 ∧
    Nat.log2 (2 * s.2.val + 2 + 1) = Nat.log2 n + 1
  rw [h₁, Nat.log2_two_mul hn]
  refine ⟨rfl, (Nat.log2_eq_iff (by omega)).mpr ⟨?_, ?_⟩⟩
  · rw [pow_succ]
    have h := Nat.log2_self_le hn
    omega
  · rw [pow_succ]
    have h := Nat.lt_log2_self (n := n)
    omega

@[reducible] private def copyOK (G : NetGraph E) (x : G.CopyEdge → Bool) : Prop :=
  ∀ s : G.Fork, x (forkIn s) = x (forkLeft s) ∧ x (forkIn s) = x (forkRight s)

omit [Fintype E] in
private theorem copyOK_const (G : NetGraph E) (x : G.CopyEdge → Bool) (h : copyOK G x)
    (p : G.CopyEdge) : x p = x (G.rootEdge p.1) := by
  obtain ⟨e, ⟨k, hk⟩⟩ := p
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hzero : k = 0
    · subst k
      rfl
    · let n := (k - 1) / 2
      have hn : n < G.fanout e - 1 := by dsimp [n]; omega
      let s : G.Fork := ⟨e, ⟨n, hn⟩⟩
      have hin : x (forkIn s) = x (G.rootEdge e) :=
        ih n (by dsimp [n]; omega) (by omega)
      by_cases hleft : k = 2 * n + 1
      · have he : (⟨e, ⟨k, hk⟩⟩ : G.CopyEdge) = forkLeft s := by
          congr 1
          exact Fin.ext hleft
        rw [he]
        exact (h s).1.symm.trans hin
      · have hright : k = 2 * n + 2 := by dsimp [n] at *; omega
        have he : (⟨e, ⟨k, hk⟩⟩ : G.CopyEdge) = forkRight s := by
          congr 1
          exact Fin.ext hright
        rw [he]
        exact (h s).2.symm.trans hin

private theorem split_eval (G : NetGraph E) (o : G.OccurrenceOrder) (x : G.CopyEdge → Bool) :
    (G.split o).eval x =
      (∏ v : G.Vertex, G.tensor v (fun i => x (G.portEdge o ⟨v, i⟩))) *
        (if copyOK G x then 1 else 0) := by
  classical
  unfold eval
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [split, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Finset.prod_const_one, mul_one]
  change _ * (∏ s : G.Fork, ind (x (forkIn s) = x (forkLeft s) ∧
    x (forkIn s) = x (forkRight s))) = _
  rw [prod_ind]
  rfl

/-- The equality trees preserve exact signed integer contraction. -/
theorem split_val (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) : (G.split o).val = G.val := by
  classical
  unfold val
  apply sum_supported (copyOK G) (fun _ => True) _ _ (fun x e => x (G.rootEdge e))
  · intro x h
    simp [split_eval G o, h]
  · simp
  · simp
  · intro x y hx hy h
    funext p
    exact (copyOK_const G x hx p).trans ((congrFun h p.1).trans (copyOK_const G y hy p).symm)
  · intro x _
    exact ⟨fun p => x p.1, fun _ => ⟨rfl, rfl⟩, rfl⟩
  · intro x h
    rw [split_eval G o, ite_eq_left h, mul_one, eval]
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    funext i
    exact copyOK_const G x h (G.portEdge o ⟨v, i⟩)

def splitOrient (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) (p : (G.split o).Port) : Bool :=
  match p with
  | ⟨.inl _, _⟩ => true
  | ⟨.inr (.inl _), j⟩ => decide (j.val = 0)
  | ⟨.inr (.inr e), _⟩ => decide (e.2.val ≠ 0)

theorem incidence_fanout (G : NetGraph E) : G.incidence = ∑ e, G.fanout e := by
  unfold incidence
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv G.label), Fintype.card_sigma]
  rfl

theorem split_ports_count (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) :
    (G.split o).incidence = 2 * (G.split o).N := by
  rw [incidence_eq]
  change (∑ v : G.Vertex ⊕ (G.Fork ⊕ G.Cap), (G.split o).arity v) =
    2 * Fintype.card G.CopyEdge
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_one]
  rw [show Fintype.card G.Fork = ∑ e : E, (G.fanout e - 1) by simp [Fintype.card_sigma],
    show Fintype.card G.Cap = ∑ e : E, (1 + if G.fanout e = 0 then 1 else 0) by
      simp [Fintype.card_sigma], Finset.sum_mul]
  rw [← incidence_eq, incidence_fanout, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Fintype.card_fin]
  split <;> omega

/-- Every label from equality-tree splitting has two ports. -/
def split_closed (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) : (G.split o).Closed := by
  refine ⟨G.splitOrient o, ?_⟩
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, ⟨k, hk⟩⟩, a⟩
    cases a
    · by_cases hz : k = 0
      · subst k
        exact ⟨⟨.inr (.inr ⟨e, ⟨0, by omega⟩⟩), 0⟩, rfl⟩
      · let s : G.Fork := ⟨e, ⟨(k - 1) / 2, by omega⟩⟩
        by_cases h : k = 2 * ((k - 1) / 2) + 1
        · refine ⟨⟨.inr (.inl s), 1⟩, Prod.ext ?_ rfl⟩
          change forkLeft s = (⟨e, ⟨k, hk⟩⟩ : G.CopyEdge)
          exact congrArg (Sigma.mk e) (Fin.ext h.symm)
        · refine ⟨⟨.inr (.inl s), 2⟩, Prod.ext ?_ rfl⟩
          change forkRight s = (⟨e, ⟨k, hk⟩⟩ : G.CopyEdge)
          apply congrArg (Sigma.mk e)
          apply Fin.ext
          change 2 * ((k - 1) / 2) + 2 = k
          omega
    · by_cases hi : k < G.fanout e - 1
      · exact ⟨⟨.inr (.inl ⟨e, ⟨k, hi⟩⟩), 0⟩, rfl⟩
      · by_cases hn : G.fanout e = 0
        · have hz : k = 0 := by omega
          subst k
          let cap : G.Cap := ⟨e, ⟨1, by simp [hn]⟩⟩
          exact ⟨⟨.inr (.inr cap), 0⟩, rfl⟩
        · let i : Fin (G.fanout e) := ⟨k - (G.fanout e - 1), by omega⟩
          let p := ((o e).symm i).val
          refine ⟨⟨.inl p.1, p.2⟩, Prod.ext ?_ rfl⟩
          change G.portEdge o p = (⟨e, ⟨k, hk⟩⟩ : G.CopyEdge)
          rw [portEdge_occurrence]
          apply congrArg (Sigma.mk e)
          apply Fin.ext
          change G.fanout e - 1 + (k - (G.fanout e - 1)) = k
          omega
  · change (G.split o).incidence = Fintype.card (G.CopyEdge × Bool)
    rw [split_ports_count G o, Fintype.card_prod]
    simp [N, Nat.mul_comm]

theorem split_size (G : NetGraph E) (o : G.OccurrenceOrder := G.occurrences) :
    G.N ≤ (G.split o).N ∧
      (G.split o).N ≤ G.N + 2 * G.incidence ∧
      (G.split o).V ≤ G.V + G.incidence + 2 * G.N ∧
      (G.split o).Δ ≤ max G.Δ 3 := by
  have hn : (G.split o).N = ∑ e : E, (1 + 2 * (G.fanout e - 1)) := by
    simp [N, Fintype.card_sigma]
  have hv : (G.split o).V = G.V +
      ((∑ e : E, (G.fanout e - 1)) + ∑ e : E, (1 + if G.fanout e = 0 then 1 else 0)) := by
    change Fintype.card (G.Vertex ⊕ (G.Fork ⊕ G.Cap)) = _
    simp [V, Fintype.card_sum, Fintype.card_sigma]
  refine ⟨?_, ?_, ?_, Δ_le _ ?_⟩
  · rw [hn, N]
    calc
      Fintype.card E = ∑ _ : E, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun e _ => by omega)
  · rw [hn, N, incidence_fanout, Finset.mul_sum]
    calc
      _ ≤ ∑ e : E, (1 + 2 * G.fanout e) := Finset.sum_le_sum (fun e _ => by omega)
      _ = _ := by simp [Finset.sum_add_distrib]
  · calc
      (G.split o).V = G.V + ((∑ e : E, (G.fanout e - 1)) +
        ∑ e : E, (1 + if G.fanout e = 0 then 1 else 0)) := hv
      _ ≤ G.V + ∑ e : E, (G.fanout e + 2) := by
        rw [← Finset.sum_add_distrib]
        apply Nat.add_le_add_left
        apply Finset.sum_le_sum
        intro e _
        split <;> omega
      _ = _ := by
        simp [Finset.sum_add_distrib, incidence_fanout, N, add_assoc, Nat.mul_comm]
  · rintro (v | (s | e))
    · exact (G.arity_le_Δ v).trans (le_max_left ..)
    · exact le_max_right ..
    · exact (show 1 ≤ 3 by decide).trans (le_max_right ..)

end

end DLP.Net.NetGraph
