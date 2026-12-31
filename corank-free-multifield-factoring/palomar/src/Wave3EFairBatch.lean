/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3DBatchLaws
public import BitTapeFairStop
public import BitTapeDFSReverse
public import BitTapeCompact
import all BitTapeFairStop
import all BitTapeDFSReverse
import all BitTapeCompact

@[expose] public section

namespace Wave3EFairBatch

open BitTape Filter MeasureTheory IntegerInputScales
open scoped Classical

private theorem trace_length {I Γ Q : Type} {P : Draw.Rule I Γ Q} {q r : Q}
    {m s : Store I Γ} {coins : List Bool} {n : ℕ} (h : Draw.Runs P q m r s coins n) :
    coins.length ≤ n := by
  induction h with
  | refl => simp
  | @single q m r s coins b eq =>
    have length := congrArg (fun x : Q × Store I Γ × List Bool => x.2.2.length) eq
    cases hh : (P q (peek m)).1 <;> simp [Draw.step, hh] at length <;> omega
  | trans _ _ h₁ h₂ =>
    rw [List.length_append]
    exact Nat.add_le_add h₁ h₂
  | mono _ le h => exact h.trans le

/-- A paid run with a matching stream trace determines the output store
from the first cost bits. Matching traces may have different lengths
a priori, so compare the actual stopped machine paths. -/
theorem store_agrees {I : Type} (block : Draw.Block I) (start : Store I Cell)
    (result : Stream → Store I Cell) (coins : Stream → List Bool) (cost : ℕ)
    (paid : ∀ w, block.Exec start (result w) (coins w) cost)
    (covers : ∀ w, Draw.Covers w 0 (coins w))
    {w v : Stream} (agree : ∀ i < cost, w i = v i) : result w = result v := by
  let M := Draw.compile block.rule block.done
  let x := enter block.start (Block.fill block.Aux start) 0
  let y (u : Stream) := enter block.done (Block.fill block.Aux (result u)) (0+(coins u).length)
  have run (u : Stream) : M.Halts u x (y u) (2*cost) :=
    (paid u).paid 0 u (covers u)
  have length : (coins w).length ≤ cost := trace_length (paid w)
  obtain ⟨stop, tw, _, hw, _⟩ := run w
  obtain ⟨_, tv, _, hv, _⟩ := run v
  have prefixAgree : ∀ i < (M.after x tw w).cursor, w i = v i := by
    change M.after x tw w = y w at hw
    rw [hw]
    intro i hi
    apply agree i
    change i < 0+(coins w).length at hi
    omega
  have hwv : M.after x tw v = y w := (M.path_agree x tw w v prefixAgree tw le_rfl).symm.trans hw
  have state : y w = y v := by
    have extend (t : ℕ) (within : t ≤ tw+tv) {z}
        (hit : M.after x t v = z) (stopped : M.stop z.control = true) :
        M.after x (tw+tv) v = z := by
      change (M.next v)^[tw+tv] x = z
      change (M.next v)^[t] x = z at hit
      rw [←Nat.sub_add_cancel within, Function.iterate_add_apply, hit, Machine.fixed stopped]
    exact (extend tw (by omega) hwv stop).symm.trans (extend tv (by omega) hv (run v).1)
  have store := (Draw.enter_injective state).1
  exact funext fun i => congrFun store (.inl i)

/-- The compact result flag supplies measurability on the same fair-bit
space as the batch retry theorem. -/
theorem compact_success_measurable (block : Draw.Block Compact.Stack)
    (N j fuel cost : ℕ) (out : Stream → Option ℕ) (coins : Stream → List Bool)
    (paid : ∀ w, block.Exec (Compact.source N j fuel) (Compact.output N (out w)) (coins w) cost)
    (covers : ∀ w, Draw.Covers w 0 (coins w)) :
    MeasurableSet {w : BitZFair.Bits | (out w).isSome = true} := by
  apply BitTape.Fair.Determined.measurable (q := cost)
  intro w v h hw
  have stores := store_agrees block (Compact.source N j fuel)
    (fun w => Compact.output N (out w)) coins cost paid covers h
  have flag := congrFun stores Compact.Stack.flag
  change [Cell.bit (out w).isSome] = [Cell.bit (out v).isSome] at flag
  change (out w).isSome = true at hw
  change (out v).isSome = true
  exact (Cell.bit.inj (List.cons.inj flag).1).symm.trans hw

/-- Count a failure predicate on actual fair prefix words. The
decoder can use the entire prefix and may map many words to one value. -/
theorem fair_prefix_probability {Ω : Type*} (n : ℕ) (decode : (Fin n → Bool) → Ω)
    (bad : Ω → Prop) :
    BitZFair.law.real {w | bad (decode (BitZFair.cut n w))} =
      ((Finset.univ.filter (fun x => bad (decode x))).card : ℝ) * (1/2)^n := by
  let K : Finset (Fin n → Bool) := Finset.univ.filter (fun x => bad (decode x))
  have cover : {w | bad (decode (BitZFair.cut n w))} = ⋃ x ∈ K, BitZFair.part x := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, K, Finset.mem_filter, Finset.mem_univ, true_and,
      BitZFair.part]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have disjoint : (K : Set (Fin n → Bool)).PairwiseDisjoint BitZFair.part := by
    intro a _ b _ ne
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact ne ((show BitZFair.cut n w = a from ha).symm.trans hb)
  rw [cover, measureReal_biUnion_finset disjoint (fun x _ => BitZFair.measurable_part x)]
  simp only [BitZFair.mass, Finset.sum_const, nsmul_eq_mul, K]

/-- Charge a failure after a stage is reached at a bounded stopping
prefix. Disjoint histories can end at different cursor positions.
Each tail bound is applied to fresh bits only, so the number of
histories does not multiply the charge. -/
theorem reached_failure_bound {J : Type*} (histories : Finset J) (depth : J → ℕ)
    (entered tailFailure : J → Set BitZFair.Bits) (failure : Set BitZFair.Bits) (price : ℝ)
    (priceNonneg : 0 ≤ price)
    (determined : ∀ j ∈ histories, BitTape.Fair.Determined (depth j) (entered j))
    (disjoint : (histories : Set J).PairwiseDisjoint entered)
    (tailMeasurable : ∀ j ∈ histories, MeasurableSet (tailFailure j))
    (tailPrice : ∀ j ∈ histories, BitZFair.law.real (tailFailure j) ≤ price)
    (covers : failure ⊆ ⋃ j ∈ histories, entered j ∩ BitTape.Fair.drop (depth j) ⁻¹' tailFailure j) :
    BitZFair.law.real failure ≤ price := by
  have hEntered := measureReal_biUnion_finset (μ := BitZFair.law) disjoint (fun j hj => (determined j hj).measurable)
  have total : (∑ j ∈ histories, BitZFair.law.real (entered j)) ≤ 1 := by
    rw [← hEntered]
    exact measureReal_le_one
  calc
    _ ≤ ∑ j ∈ histories,
        BitZFair.law.real (entered j ∩ BitTape.Fair.drop (depth j) ⁻¹' tailFailure j) :=
      (measureReal_mono covers (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ histories, BitZFair.law.real (entered j) * price := by
      apply Finset.sum_le_sum
      intro j hj
      rw [(determined j hj).independent (tailMeasurable j hj)]
      exact mul_le_mul_of_nonneg_left (tailPrice j hj) measureReal_nonneg
    _ ≤ price := by
      rw [← Finset.sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right total priceNonneg

/-- A terminal stage tag is charged to a larger event on the same tape.
The five phases can each spend one tenth of the probability budget. -/
theorem terminal_failure_sum {I : Type*} [Fintype I] (hCard : Fintype.card I = 5)
    (failed priced : I → Set BitZFair.Bits)
    (included : ∀ i, failed i ⊆ priced i)
    (charges : ∀ i, BitZFair.law.real (priced i) ≤ 1/10) :
    (∑ i, BitZFair.law.real (failed i)) ≤ 1/2 := by
  calc
    _ ≤ ∑ _i : I, (1/10 : ℝ) := Finset.sum_le_sum
      (fun i _ => (measureReal_mono (included i) (measure_ne_top _ _)).trans (charges i))
    _ = 1/2 := by simp [hCard]; norm_num

/-- The compact batch success statement follows from a certified
finite run and stage charges on that run's stream. A run at N=0 is
irrelevant to the eventual statement. -/
theorem fixed_batch_floor {I : Type*} [Fintype I] (hCard : Fintype.card I = 5)
    (block : Draw.Block Compact.Stack)
    (index fuel cost : ℕ → ℕ → ℕ) (out : ℕ → ℕ → Stream → Option ℕ)
    (coins : ℕ → ℕ → Stream → List Bool)
    (paid : ∀ N k, 0 < N → ∀ w,
      block.Exec (Compact.source N (index N k) (fuel N k)) (Compact.output N (out N k w))
        (coins N k w) (cost N k))
    (coversCoins : ∀ N k, 0 < N → ∀ w, Draw.Covers w 0 (coins N k w))
    (failed priced : ℕ → ℕ → I → Set BitZFair.Bits)
    (hSchedule : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      {x | (out N k x).isSome = true}ᶜ ⊆ ⋃ i ∈ Finset.univ, failed N k i ∧
      (∀ i, failed N k i ⊆ priced N k i ∧ BitZFair.law.real (priced N k i) ≤ 1/10)) :
    ∃ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∃ w : ℝ, 0 < w ∧ ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
        w * Real.exp (-η * H N) ≤ BitZFair.law.real {x | (out N k x).isSome = true} := by
  apply hSchedule.mono
  intro k schedule η hη
  refine ⟨1/2, by norm_num, ?_⟩
  filter_upwards [schedule, eventually_gt_atTop (0 : ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N data Npos Hnonneg
  intro composite
  obtain ⟨covers, ledger⟩ := data composite
  have measurable := compact_success_measurable block N (index N k) (fuel N k) (cost N k)
    (out N k) (coins N k) (paid N k Npos) (coversCoins N k Npos)
  have sum := terminal_failure_sum hCard (failed N k) (priced N k)
    (fun i => (ledger i).1) (fun i => (ledger i).2)
  have half := Wave3DBatchLaws.fair_batch_probability_floor Finset.univ (failed N k) _ (1/2)
    measurable covers sum
  have small : Real.exp (-η * H N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) Hnonneg)
  linarith only [half, small]

end Wave3EFairBatch

#print axioms Wave3EFairBatch.store_agrees
#print axioms Wave3EFairBatch.compact_success_measurable

#print axioms Wave3EFairBatch.fair_prefix_probability
#print axioms Wave3EFairBatch.terminal_failure_sum

#print axioms Wave3EFairBatch.fixed_batch_floor

#print axioms Wave3EFairBatch.reached_failure_bound
