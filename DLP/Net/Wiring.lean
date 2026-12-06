module

public import DLP.Net.Core

@[expose] public section

namespace DLP.Net.NetGraph

variable {E : Type}

/-- A closed graph has exactly two ports per edge, oriented independently of
the endpoints. Parallel edges and loops are allowed. -/
structure Closed (G : NetGraph E) where
  orient : G.Port → Bool
  twoEnds : Function.Bijective (fun p => (G.label p, orient p))

def Closed.address {G : NetGraph E} (c : G.Closed) (p : G.Port) : E × Bool :=
  (G.label p, c.orient p)

noncomputable def Closed.ports {G : NetGraph E} (c : G.Closed) : G.Port ≃ E × Bool :=
  Equiv.ofBijective c.address c.twoEnds

/-- Opposite ends of every wire are on opposite sides. -/
def Bipartite (G : NetGraph E) : Prop :=
  ∃ side : G.Vertex → Bool, Function.Bijective (fun p : G.Port => (G.label p, side p.1))

@[reducible] def subdivide [Fintype E] (G : NetGraph E) (c : G.Closed) : NetGraph (E × Bool) where
  Vertex := G.Vertex ⊕ E
  arity
    | .inl v => G.arity v
    | .inr _ => 2
  port
    | .inl v, i => c.address ⟨v, i⟩
    | .inr e, i => (e, finTwoEquiv i)
  tensor
    | .inl v, x => G.tensor v x
    | .inr _, x => ind (x 0 = x 1)

/-- Original vertices are on side false and the binary equalities on side true. -/
def subdivideSide [Fintype E] (G : NetGraph E) (c : G.Closed) :
    (G.subdivide c).Vertex → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem subdivide_twoEnds [Fintype E] (G : NetGraph E) (c : G.Closed) :
    Function.Bijective (fun p : (G.subdivide c).Port =>
      ((G.subdivide c).label p, G.subdivideSide c p.1)) := by
  constructor
  · rintro ⟨v | e, i⟩ ⟨w | a, j⟩ h
    · have hp : (⟨v, i⟩ : G.Port) = ⟨w, j⟩ := c.twoEnds.1 (congrArg Prod.fst h)
      exact congrArg (fun p : G.Port => (⟨.inl p.1, p.2⟩ : (G.subdivide c).Port)) hp
    · have hh := congrArg Prod.snd h
      cases hh
    · have hh := congrArg Prod.snd h
      cases hh
    · have hp : (e, finTwoEquiv i) = (a, finTwoEquiv j) := congrArg Prod.fst h
      have he : e = a := congrArg Prod.fst hp
      subst a
      have hi : i = j := finTwoEquiv.injective (congrArg Prod.snd hp)
      subst j
      rfl
  · rintro ⟨p, a⟩
    cases a
    · obtain ⟨⟨v, i⟩, hi⟩ := c.twoEnds.2 p
      exact ⟨⟨.inl v, i⟩, Prod.ext hi rfl⟩
    · exact ⟨⟨.inr p.1, finTwoEquiv.symm p.2⟩,
        Prod.ext (Prod.ext rfl (finTwoEquiv.apply_symm_apply _)) rfl⟩

theorem subdivide_bipartite [Fintype E] (G : NetGraph E) (c : G.Closed) :
    (G.subdivide c).Bipartite :=
  ⟨G.subdivideSide c, G.subdivide_twoEnds c⟩

theorem closed_incidence [Fintype E] (G : NetGraph E) (c : G.Closed) :
    G.incidence = 2 * G.N := by
  unfold incidence N
  rw [Fintype.card_congr c.ports, Fintype.card_prod]
  simp [Nat.mul_comm]

private theorem subdivide_eval [Fintype E] [DecidableEq E] (G : NetGraph E) (c : G.Closed)
    (x : E × Bool → Bool) :
    (G.subdivide c).eval x =
      (∏ v : G.Vertex, G.tensor v (fun i => x (c.address ⟨v, i⟩))) *
        ind (∀ e, x (e, false) = x (e, true)) := by
  unfold eval
  change (∏ v : G.Vertex ⊕ E, (G.subdivide c).tensor v _) = _
  rw [Fintype.prod_sum_type]
  congr 1
  rw [← prod_ind]
  rfl

theorem subdivide_val [Fintype E] [DecidableEq E] (G : NetGraph E) (c : G.Closed) :
    (G.subdivide c).val = G.val := by
  unfold val
  apply sum_supported (fun x : E × Bool → Bool => ∀ e, x (e, false) = x (e, true))
    (fun _ => True) _ _ (fun x e => x (e, false))
  · intro x h
    simp [subdivide_eval, ind, h]
  · simp
  · simp
  · intro x y hx hy h
    funext p
    obtain ⟨e, a⟩ := p
    have he := congrFun h e
    cases a
    · exact he
    · exact (hx e).symm.trans (he.trans (hy e))
  · intro x _
    exact ⟨fun p => x p.1, fun _ => rfl, rfl⟩
  · intro x h
    rw [subdivide_eval, show ind (∀ e, x (e, false) = x (e, true)) = 1 by simp [ind, h],
      mul_one, eval]
    apply Finset.prod_congr rfl
    intro v _
    congr 1
    funext i
    change x (G.port v i, c.orient ⟨v, i⟩) = x (G.port v i, false)
    cases c.orient ⟨v, i⟩
    · rfl
    · exact (h _).symm

theorem subdivide_size [Fintype E] (G : NetGraph E) (c : G.Closed) :
    (G.subdivide c).N = 2 * G.N ∧
      (G.subdivide c).V = G.V + G.N ∧ (G.subdivide c).Δ ≤ max G.Δ 2 := by
  refine ⟨?_, ?_, Δ_le _ ?_⟩
  · simp [N, Fintype.card_prod, Nat.mul_comm]
  · change Fintype.card (G.Vertex ⊕ E) = _
    exact Fintype.card_sum
  · rintro (v | e)
    · exact (G.arity_le_Δ v).trans (le_max_left ..)
    · exact le_max_right .. 

end DLP.Net.NetGraph
