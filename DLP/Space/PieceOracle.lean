/-
Adapted from PiecesCounted/Oracle.lean and PiecesCounted/Assume.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PiecesCounted.Oracle
public import PiecesCounted.Assume
import PiecesCounted.Basic
import PiecesCounted.Sizes
import PiecesCounted.PaddedData
import QueryMachines.CombRuns

@[expose] public section

namespace DLP.Space

open Groundwork QueryMachines PiecesCounted

/-- The counted pieces time bound with a separate space allowance. -/
def ComputesIn (Alg : Stepped (List Unit × Question) Answer) (D : Data)
    (c : ℕ) (space : ℕ → ℕ) : Prop :=
  ∀ (g : List Unit × Question) (a : Answer), D.oracle g = some a →
    Alg.Runs g (steps c g.1.length) (space g.1.length) a

/-- A polynomial-space certificate also meets the original ETH pieces contract
after increasing its one shared parameter. -/
theorem isPieces_of_computesIn {ρ : ℝ} {c p : ℕ} {D : Data}
    {Alg : Stepped (List Unit × Question) Answer} (hD : D.Is ρ c)
    (hAlg : Nonempty (IsPolyT Alg)) (hC : ComputesIn Alg D c fun lam => (2 * lam) ^ p) :
    IsPieces ρ (max c p) D Alg := by
  refine ⟨hD.grow le_rfl hD.rho_lt (le_max_left _ _), hAlg, ?_⟩
  intro g a hg
  have hl := (oracle_eq_some hg).1
  apply (hC g a hg).mono (steps_le_of_le _ (le_max_left _ _))
  refine (pow_two_mul_le hl (le_max_right c p)).trans ?_
  unfold PiecesCounted.room
  exact (Nat.le_add_right _ 8).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- Substitute a pieces evaluator while retaining its own space allowance. -/
theorem oracleFromAlgorithmIn (Q α β : Type) [HasSize Q]
    (M : QueryMachine (Q ⊕ (List Unit × Question)) Answer α β)
    (Alg : Stepped (List Unit × Question) Answer) (D : Data) (c : ℕ)
    (space : ℕ → ℕ) (hspace : Monotone space) (hC : ComputesIn Alg D c space)
    (O : Q → Option Answer) (w : Q → ℕ) (a : α) (T S Λ SQ : ℕ) (b : β)
    (hSQ : ∀ x v, O x = some v → size x + size v ≤ SQ)
    (hM : M.Within (Sum.elim O fun g => if g.1.length ≤ Λ then D.oracle g else none)
      (Sum.elim (fun x => w x + 2) (price c)) a T S b) :
    (withAlgorithm M Alg).Within O w a T (S + space Λ + SQ + 4) b := by
  have key := stSubstWithin (Q ⊕ (List Unit × Question)) Answer Q Answer Unit α β M
    (passOrRun Alg) (Sum.elim O fun g => if g.1.length ≤ Λ then D.oracle g else none) O
    (Sum.elim (fun x => w x + 2) (price c)) w () a T S (max (space Λ + 1) (SQ + 2)) b
    (Sum.elim w fun g => steps c g.1.length) hM ?_ ?_
  · obtain ⟨own, L, hr, hle⟩ := key
    refine ⟨own, L, QueryMachine.Runs.mono
      (stMapInRuns _ _ _ _ _ (fun a : α => ((), a)) (M.subst (passOrRun Alg)) O a own _ L b hr)
      le_rfl ?_, hle⟩
    have e : size () = 1 := rfl
    rw [e]
    omega
  · rintro (x | g) v hv
    · have hv' : O x = some v := hv
      have := hSQ x v hv'
      exact (passOrRun_pass Alg O w hv').mono le_rfl (by omega)
    · have hv' : (if g.1.length ≤ Λ then D.oracle g else none) = some v := hv
      split at hv'
      · rename_i hg
        have := hspace hg
        exact (passOrRun_run O w (hC g v hv')).mono le_rfl (by omega)
      · cases hv'
  · rintro (x | g) <;> exact le_rfl

/-- A contribution from carrying a trimmed query and the answer across the two calls. -/
def trimRoom (c p lam : ℕ) : ℕ := (2 * lam) ^ (max (2 * (c + 2) + c + 2) p + 6)

private theorem trim_room_sizes {ρ : ℝ} {c p : ℕ} {D : Data} (hD : D.Is ρ c)
    {g : List Unit × Question} {a : Answer} (hg : (trimmed D).oracle g = some a) :
    max (size g + (2 * g.1.length) ^ p) (size a + 2) + 1 ≤ trimRoom c p g.1.length ∧
    max (size g + (2 * g.1.length) ^ p) ((2 * g.1.length) ^ p + 1) + 1 ≤
      trimRoom c p g.1.length := by
  have hl := (oracle_eq_some hg).1
  let X := 2 * g.1.length
  let n := max (2 * (c + 2) + c + 2) p
  have hX : 2 ≤ X := by omega
  have hY : X ≤ X ^ n := Nat.le_self_pow (by dsimp [n]; omega) _
  have hY2 : 2 ≤ X ^ n := hX.trans hY
  have hYp : X ^ p ≤ X ^ n := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hTrim := (trimmed_is hD).grow le_rfl hD.rho_lt (Nat.le_add_right c 2)
  have hC := hTrim.size_question_le hg
  have hA := hTrim.size_answer_le hg
  have hc : c + 2 ≤ X ^ (c + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX _)
  have hnc : c + 2 ≤ n := (by omega : c + 2 ≤ 2 * (c + 2) + c + 2).trans (le_max_left _ _)
  have hnc' : (c + 2) + 1 ≤ n := (by omega : (c + 2) + 1 ≤ 2 * (c + 2) + c + 2).trans (le_max_left _ _)
  have hnc'' : (c + 2) + (c + 2) ≤ n :=
    (by omega : (c + 2) + (c + 2) ≤ 2 * (c + 2) + c + 2).trans (le_max_left _ _)
  have hc' : (c + 2) * g.1.length ≤ X ^ n := by
    have hlen : g.1.length ≤ X := by omega
    exact (Nat.mul_le_mul hc hlen).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hnc')
  have hnp : X ^ (c + 2) ≤ X ^ n := Nat.pow_le_pow_right (by omega) hnc
  have hnpp : X ^ (c + 2) * X ^ (c + 2) ≤ X ^ n := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) hnc''
  have q : size g ≤ 25 * X ^ n := by
    change size g ≤ X ^ (c + 2) + 14 * g.1.length + 2 * ((c + 2) * g.1.length) + 11 at hC
    omega
  have r : size a ≤ 8 * X ^ n := by
    change size a ≤ X ^ (c + 2) * (X ^ (c + 2) + 2) +
      ((c + 2) * g.1.length + 4 * g.1.length) + 2 at hA
    rw [Nat.mul_add] at hA
    omega
  have ht : 32 * X ^ n ≤ trimRoom c p g.1.length := by
    change 32 * X ^ n ≤ X ^ (n + 6)
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ ((by decide : 32 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hX _))
  change max (size g + X ^ p) (size a + 2) + 1 ≤ trimRoom c p g.1.length ∧
    max (size g + X ^ p) (X ^ p + 1) + 1 ≤ trimRoom c p g.1.length
  constructor <;> apply le_trans _ ht <;> omega

/-- Trimming the cap keeps polynomial space for an evaluator that already has it. -/
theorem assumeComputesIn {D : Data} {ρ : ℝ} {c p : ℕ} {Alg : Stepped (List Unit × Question) Answer}
    (hD : D.Is ρ c) (hC : ComputesIn Alg D c fun lam => (2 * lam) ^ p) :
    ComputesIn (assumeAlg Alg) (trimmed D) (c + 2) (trimRoom c p) := by
  intro g a hg
  obtain ⟨hl, ha⟩ := oracle_eq_some hg
  have bounds := trim_room_sizes (p := p) hD hg
  have bt := four_steps_le c hl
  have bpos : 1 ≤ steps c g.1.length := Nat.one_le_two_pow
  have one : ∀ a₀, Alg.Runs (firstQ g) (steps c g.1.length) ((2 * g.1.length) ^ p) a₀ →
      afterFirst (g, a₀) = .inl a →
      (assumeAlg Alg).Runs g (steps (c + 2) g.1.length) (trimRoom c p g.1.length) a := by
    intro a₀ h1 h2
    exact (assumeAlg_runs_one h1 h2).mono (by omega) (by simpa [Nat.add_assoc] using bounds.1)
  have two : ∀ a₀ g', Alg.Runs (firstQ g) (steps c g.1.length) ((2 * g.1.length) ^ p) a₀ →
      afterFirst (g, a₀) = .inr g' →
      Alg.Runs g' (steps c g.1.length) ((2 * g.1.length) ^ p) a →
      (assumeAlg Alg).Runs g (steps (c + 2) g.1.length) (trimRoom c p g.1.length) a := by
    intro a₀ g' h1 h2 h3
    exact (assumeAlg_runs_two h1 h2 h3).mono (by omega) bounds.2
  obtain ⟨u, q⟩ := g
  dsimp only at hl ha one two ⊢
  rcases q with q | q | q | q | q
  · exact one a (hC _ a hg) rfl
  · exact one a (hC _ a hg) rfl
  · obtain ⟨tr, i⟩ := q
    simp only [Data.answer] at ha
    split at ha
    · rename_i hi
      have hi' : i ∈ (D.fam u.length).I := hi
      have ea : a = .inl ((trimmed D).cap u.length tr i : ℤ) := (Option.some.inj ha).symm
      subst ea
      have e : afterFirst ((u, .inr (.inr (.inl (tr, i)))), .inl (D.cap u.length tr i : ℤ)) = .inl (.inl ((trimmed D).cap u.length tr i : ℤ)) := by
        rw [trimmed_cap, ← ite_cast_min]
        rfl
      exact one _ (hC _ _ (oracle_cap hl hi' tr)) e
    · cases ha
  · exact one a (hC _ a hg) rfl
  · obtain ⟨⟨tr, side⟩, i, l1, l2, θ⟩ := q
    simp only [Data.answer] at ha
    split at ha
    · rename_i hi
      have ea : a = .inl ((trimmed D).fn u.length tr side i (toBits _ l1, toBits _ l2) θ) := (Option.some.inj ha).symm
      obtain ⟨hi, e1, e2, e3⟩ := hi
      have hi' : i ∈ (D.fam u.length).I := hi
      have e1' : l1.length = u.length := e1
      have e2' : l2.length = u.length := e2
      have e3' : θ.length = min (D.cap u.length tr i) (2 * u.length) := e3.trans (trimmed_cap D _ _ _)
      have r1 := hC _ _ (oracle_cap hl hi' tr)
      by_cases hc : D.cap u.length tr i ≤ 2 * u.length
      · rw [min_eq_left hc] at e3'
        have hp : ((D.cap u.length tr i : ℕ) : ℤ) ≤ ((2 * u.length : ℕ) : ℤ) := by exact_mod_cast hc
        have e : afterFirst ((u, .inr (.inr (.inr (.inr ((tr, side), i, l1, l2, θ))))), .inl (D.cap u.length tr i : ℤ)) = .inr (u, .inr (.inr (.inr (.inr ((tr, side), i, l1, l2, θ))))) :=
          ite_eq_left hp
        rw [trimmed_fn_of_le hc] at ea
        subst ea
        exact two _ _ r1 e (hC _ _ (oracle_fn hl hi' side e1' e2' e3'))
      · rw [min_eq_right (by omega)] at e3'
        have hn : ¬ ((D.cap u.length tr i : ℕ) : ℤ) ≤ ((2 * u.length : ℕ) : ℤ) := by exact_mod_cast hc
        have t1 : (θ.take u.length).length = u.length := by rw [List.length_take]; omega
        have t2 : (θ.drop u.length).length = u.length := by rw [List.length_drop]; omega
        cases side
        · have e : afterFirst ((u, .inr (.inr (.inr (.inr ((tr, false), i, l1, l2, θ))))), .inl (D.cap u.length tr i : ℤ)) = .inl (.inl (if l1 ++ l2 = θ then 1 else 0)) := ite_eq_right hn
          rw [trimmed_fn_first hc, bitsOf_toBits e1', bitsOf_toBits e2'] at ea
          subst ea
          exact one _ r1 e
        · cases tr
          · have e : afterFirst ((u, .inr (.inr (.inr (.inr ((false, true), i, l1, l2, θ))))), .inl (D.cap u.length false i : ℤ)) =
                .inr (u, .inr (.inr (.inr (.inl (i, θ.take u.length, θ.drop u.length, l1, l2))))) := ite_eq_right hn
            rw [trimmed_fn_row hc] at ea
            subst ea
            exact two _ _ r1 e (hC _ _ (oracle_value hl hi' t1 t2 e1' e2'))
          · have e : afterFirst ((u, .inr (.inr (.inr (.inr ((true, true), i, l1, l2, θ))))), .inl (D.cap u.length true i : ℤ)) =
                .inr (u, .inr (.inr (.inr (.inl (i, θ.take u.length, l1, θ.drop u.length, l2))))) := ite_eq_right hn
            rw [trimmed_fn_col hc] at ea
            subst ea
            exact two _ _ r1 e (hC _ _ (oracle_value hl hi' t1 e1' t2 e2'))
    · cases ha

end DLP.Space
