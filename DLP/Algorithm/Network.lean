module

public import DLP.Net.Procs.Assembly
public import DLP.Engine

@[expose] public section

namespace DLP.Algorithm

open Groundwork Groundwork.Prog DLP.Net DLP.Net.NetGraph DLP.Engine

set_option maxHeartbeats 1200000

/-- The semantic data associated to a binary interval request. The multiplier width
is doubled so its checked product contains all the bits of an input product. -/
structure Interval (M : Type) where
  b : ℕ
  multiplier : ParsimoniousMultiplier (2 * b)
  parameter : M
  lower : ℕ
  upper : ℕ
  limit : ℕ
  field : FieldCode
  precision : ℕ
  target : List ℕ
  inverse : List ℕ

namespace Interval

variable {M : Type}

noncomputable abbrev graph (I : Interval M) :=
  weightedAssembly I.multiplier I.lower I.upper I.limit I.field
    (2 ^ I.precision) I.target I.inverse

def code (I : Interval M) : I.graph.Vertex → TensorCode :=
  weightedAssemblyCode I.multiplier I.lower I.upper I.limit I.field
    (2 ^ I.precision) I.target I.inverse

def packedValue (I : Interval M) : ℤ :=
  packedZ I.b I.lower I.upper I.limit (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)

noncomputable def describe (I : Interval M) (order : I.graph.PortOrdering) (g : ℕ) (hg : 0 < g) :
    ProcContext M :=
  order.describe (order.greedy hg) I.code I.parameter I.field (2 ^ I.precision)
    (PortOrdering.P I.graph g) (1 + I.graph.V * (I.precision * I.field.2.length))

structure Valid [Enc M] (I : Interval M) (E : MultiplierEvaluator M) : Prop where
  width : 2 ≤ I.b
  upper : I.upper ≤ 2 ^ I.b
  limit : I.limit ≤ 2 ^ I.b
  characteristic : 1 < I.field.1
  degree : 0 < I.field.2.length
  radix : I.field.1 ≤ 2 ^ I.precision
  realizes : E.Realizes I.parameter I.multiplier

variable [Enc M] [HasSize M] [Carried M]

theorem given (I : Interval M) (E : MultiplierEvaluator M) (hI : I.Valid E)
    (order : I.graph.PortOrdering) {g : ℕ} (hg : 0 < g) :
    let c := I.describe order g hg
    Given.IsGivenNetwork (Given.ofProcs (procedures E)) Given.noTable c
      (order.greedyNet hg) (maxPorts c) (weightBits c) 1 (procedureSpace c g) := by
  simpa only [describe, maxPorts, weightBits, PortOrdering.describe, List.length_replicate, code] using
    weightedAssembly_isGivenNetwork E I.parameter hg I.multiplier hI.realizes
      I.lower I.upper I.limit I.field hI.characteristic hI.degree I.precision hI.radix
      I.target I.inverse order

omit [HasSize M] [Carried M] in
theorem value (I : Interval M) (E : MultiplierEvaluator M) (hI : I.Valid E)
    (order : I.graph.PortOrdering) {g : ℕ} (hg : 0 < g) :
    (order.greedyNet hg).value = I.packedValue :=
  weightedAssembly_full_value hg I.multiplier I.lower I.upper I.limit hI.upper hI.limit
    I.field (2 ^ I.precision) I.target I.inverse order

omit [Enc M] [HasSize M] [Carried M] in
theorem mass_le (I : Interval M) (order : I.graph.PortOrdering) :
    I.graph.incidence ≤ 44400 * (I.b + 1) := by
  rw [order.incidence_eq_twice_edges]
  have h := (assemble_full_size I.multiplier I.lower I.upper I.limit
    (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)).2.1
  change I.graph.N ≤ 22200 * (I.b + 1) at h
  omega

omit [Enc M] [HasSize M] [Carried M] in
theorem width_le_mass (I : Interval M) (order : I.graph.PortOrdering) :
    I.b ≤ I.graph.incidence := by
  rw [order.incidence_eq_twice_edges]
  have h := (assemble_full_size I.multiplier I.lower I.upper I.limit
    (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)).1
  change 16 * I.b ≤ I.graph.N at h
  omega

omit [Enc M] [HasSize M] [Carried M] in
theorem degree_le_mass (I : Interval M) (order : I.graph.PortOrdering) (hb : 2 ≤ I.b) :
    I.graph.Δ ^ 4 ≤ 544 ^ 4 * I.graph.incidence ^ 3 := by
  have h := (assemble_full_size I.multiplier I.lower I.upper I.limit
    (packedOn I.field (2 ^ I.precision) I.target)
    (packedOn I.field (2 ^ I.precision) I.inverse)).2.2.2
  change (I.graph.Δ : ℝ) ≤ 272 * ((I.b : ℝ) + 1) ^ ((3 : ℝ) / 4) at h
  have hs : (I.b : ℝ) + 1 ≤ 2 * I.graph.incidence := by
    exact_mod_cast (show I.b + 1 ≤ 2 * I.graph.incidence from by have := I.width_le_mass order; omega)
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) I.graph.Δ) h 4
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (I.b : ℝ) + 1),
    show (3 : ℝ) / 4 * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h'
  have h'' := h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 3)
    (by positivity))
  have hc : (272 : ℝ) ^ 4 * (2 * I.graph.incidence) ^ 3 ≤
      (544 : ℝ) ^ 4 * I.graph.incidence ^ 3 := by
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact_mod_cast h''.trans hc

end Interval

/-- Analytic constants in the graph degree bound can be absorbed into M9's
linear budget, with the schedule and padding unchanged. -/
theorem root_load {n k U P mass Δ a : ℕ} (_hn : 2 ≤ n) (hk : 0 < k) (hkn : k ^ 40 ≤ n)
    (hU : U ≤ mass) (hm : mass ≤ n) (_ha : 1 ≤ a)
    (hΔ : Δ ^ 4 ≤ a ^ 4 * n ^ 3) (hP : P ≤ max 1 (mass / bins k + Δ)) :
    U + bins k * P ≤ (5 + 3 * a) * n := by
  have h32 : k ^ 32 ≤ n := (Nat.pow_le_pow_right hk (by decide)).trans hkn
  have h8 : k ^ 8 ≤ n := (Nat.pow_le_pow_right hk (by decide)).trans hkn
  have hd : k ^ 8 * Δ ≤ a * n := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (Nat.zero_le _)
    calc
      (k ^ 8 * Δ) ^ 4 = k ^ 32 * Δ ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ n * (a ^ 4 * n ^ 3) := Nat.mul_le_mul h32 hΔ
      _ = (a * n) ^ 4 := by ring
  have hg : bins k ≤ 3 * n := Nat.mul_le_mul_left _ h8
  have hgd : bins k * Δ ≤ 3 * (a * n) := by
    rw [bins, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hd
  have hh := Nat.mul_le_mul_left (bins k) hP
  rw [← Nat.mul_max_mul_left, Nat.mul_one, Nat.mul_add] at hh
  have hdiv : bins k * (mass / bins k) ≤ mass := Nat.mul_div_le _ _
  have hprod := add_mul 5 (3 * a) n
  have hprod' := Nat.mul_assoc 3 a n
  omega

/-- Interface for a binary formatter and an executable graph layout. The semantics of
the returned context are the M8 description of the M7 greedy partition. -/
structure IntervalLayout (M : Type) [Enc M] [HasSize M] [Carried M]
    (E : MultiplierEvaluator M) where
  interval : List Bool → Interval M
  valid : List Bool → Prop
  valid_interval : ∀ x, valid x → (interval x).Valid E
  order : ∀ x, (interval x).graph.PortOrdering
  mass : List Bool → ℕ
  mass_eq : ∀ x, valid x → mass x = (interval x).graph.incidence
  mass_unary : Unary mass
  context : List Bool × List Unit → ProcContext M
  context_poly : PolyT context
  context_eq : ∀ x, valid x → ∀ g (hg : 0 < g),
    context (x, List.replicate g ()) = (interval x).describe (order x) g hg
  polynomial : ∃ d : ℕ, ∀ x, valid x → ∀ g (hg : 0 < g),
    let c := (interval x).describe (order x) g hg
    weightBits c + 1 + size c + procedureSpace c g + x.length ≤
      ((interval x).b + g + 1) ^ d

namespace IntervalLayout

variable {M : Type} [Enc M] [HasSize M] [Carried M] {E : MultiplierEvaluator M}

/-- The network family counts the paper's integer interval sums. -/
noncomputable def family (L : IntervalLayout M E) : NetworkFamily Unit Unit (ProcContext M) where
  procs := Given.ofProcs (procedures E)
  oracle := Given.noTable
  mass := L.mass
  bitSize x := (L.interval x).b
  valid := L.valid
  context := L.context
  network x g := if hg : 0 < g then (L.order x).greedyNet hg
    else describedNet E (L.context (x, [])) g
  steps _ _ := 1
  stateSize x g := procedureSpace (L.context (x, List.replicate g ())) g
  value x := (L.interval x).packedValue

theorem certified (L : IntervalLayout M E) {x₀ : ℕ} (hx₀ : 18 ≤ x₀) :
    L.family.Certified x₀ := by
  have pos (x : List Bool) : 0 < L.family.g x₀ x := by
    have := (plan_bounds hx₀ (L.mass x)).1
    change 0 < bins (scheduledK x₀ (L.mass x))
    unfold bins
    positivity
  have net (x : List Bool) :
      L.family.network x (L.family.g x₀ x) = (L.order x).greedyNet (pos x) :=
    dite_eq_left (pos x)
  have ctx (x : List Bool) (hx : L.valid x) :
      L.family.ctx x₀ x = (L.interval x).describe (L.order x) _ (pos x) :=
    L.context_eq x hx _ (pos x)
  refine ⟨L.mass_unary, L.context_poly, ?_, procedures_poly E, ?_, ?_, ⟨66600, ?_⟩, ?_⟩
  · change PolyT (fun _ : Unit => (none : Option Unit))
    fun_prop
  · intro x hx
    let g := L.family.g x₀ x
    change Given.IsGivenNetwork (Given.ofProcs (procedures E)) Given.noTable
      (L.family.ctx x₀ x) (L.family.network x g) (maxPorts (L.family.ctx x₀ x))
      (weightBits (L.family.ctx x₀ x)) 1 (procedureSpace (L.family.ctx x₀ x) g)
    rw [net x, ctx x hx]
    exact (L.interval x).given E (L.valid_interval x hx) (L.order x) (pos x)
  · intro x hx
    rw [net x]
    exact (L.interval x).value E (L.valid_interval x hx) _ (pos x)
  · intro x hx
    have hv := L.valid_interval x hx
    have hm := (L.interval x).mass_le (L.order x)
    change 2 ≤ (L.interval x).b ∧ L.mass x ≤ 66600 * (L.interval x).b
    rw [L.mass_eq x hx]
    exact ⟨hv.width, by have := hv.width; omega⟩
  · obtain ⟨d, hd⟩ := L.polynomial
    refine ⟨5 + 3 * 544, 4 * d, fun x hx => ?_⟩
    let I := L.interval x
    let n := paddedMass x₀ (L.mass x)
    let k := scheduledK x₀ (L.mass x)
    let g := L.family.g x₀ x
    have hgn : g = bins k := rfl
    let c := I.describe (L.order x) g (pos x)
    have hc : L.family.ctx x₀ x = c := L.context_eq x hx _ (pos x)
    have hv := L.valid_interval x hx
    have hmn : L.mass x ≤ n := le_max_right _ _
    have hI : I.graph.incidence = L.mass x := (L.mass_eq x hx).symm
    have hn : 2 ≤ n := hv.width.trans (((I.width_le_mass (L.order x)).trans_eq hI).trans hmn)
    have hk : 0 < k := Nat.zero_lt_of_lt ((by decide : 0 < 2).trans_le (plan_bounds hx₀ (L.mass x)).1)
    have hkn : k ^ 40 ≤ n := (plan_bounds hx₀ (L.mass x)).2.1
    constructor
    · have hU := (L.order x).greedyNet_U_le (pos x)
      have hΔ := (I.degree_le_mass (L.order x) hv.width).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hI.trans_le hmn) 3))
      change (L.family.network x g).U + g * maxPorts (L.family.ctx x₀ x) ≤ _
      have he : L.family.network x g = (L.order x).greedyNet (pos x) := dite_eq_left (pos x)
      rw [he, hc]
      change ((L.order x).greedyNet (pos x)).U + bins k * maxPorts c ≤ (5 + 3 * 544) * n
      apply root_load hn hk hkn hU (hI.trans_le hmn) (by decide : 1 ≤ 544) hΔ
      have hcapacity : maxPorts c = PortOrdering.P I.graph g := List.length_replicate
      rw [hcapacity, hgn]
      exact le_rfl
    · have hb := hd x hx g (pos x)
      have h8 : k ^ 8 ≤ n := (Nat.pow_le_pow_right hk (by decide)).trans hkn
      have hg : g ≤ 3 * n := by rw [hgn, bins]; exact Nat.mul_le_mul_left _ h8
      have hB := ((I.width_le_mass (L.order x)).trans_eq hI).trans hmn
      have hpow : I.b + g + 1 ≤ n ^ 4 := by
        have hn3 : 8 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
        rw [pow_succ]
        have := Nat.mul_le_mul_right n hn3
        omega
      change weightBits (L.family.ctx x₀ x) + 1 + size (L.family.ctx x₀ x) +
        procedureSpace (L.family.ctx x₀ x) g + x.length ≤ _
      rw [hc, pow_mul]
      exact hb.trans (Nat.pow_le_pow_left hpow _)

theorem exists_counting_tm2 (L : IntervalLayout M E) :
    ∃ (N : Turing.TM2ComputableAux Bool Bool) (a : ℝ), 0 < a ∧
      (∀ k, Finite (N.tm.Γ k)) ∧ CountsWithin L.family N a := by
  obtain ⟨x₀, hx₀, h⟩ := exists_timeEngine Unit Unit (ProcContext M)
  exact h _ (L.certified hx₀)

theorem exists_counting_tm2_time_space (L : IntervalLayout M E)
    {M' : CliqueMachine} {x₀ C₀ : ℕ} {room : ℕ → ℕ → ℕ → ℕ}
    (solver : CliqueSolver M' x₀ C₀ room) (hroom : PolynomialCliqueRoom x₀ room) (host : SpaceHost) :
    ∃ (N : Turing.TM2ComputableAux Bool Bool) (a : ℝ) (c d : ℕ), 0 < a ∧
      (∀ k, Finite (N.tm.Γ k)) ∧ CountsWithin L.family N a ∧
      ∀ x, L.valid x → FitsCells N x (c * (L.interval x).b ^ d) :=
  exists_time_space_of_solver solver hroom host L.family (L.certified solver.levelZero)

end IntervalLayout
end DLP.Algorithm
