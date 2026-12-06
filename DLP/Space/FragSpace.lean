/-
Fragment placement follows eth’s ToTuring/TM/Run.lean and ToTuring/TM/Frag.lean.
Upstream copyright (c) 2026 Anthropic, PBC.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ToTuring.TM.Frag
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DLP.Space

open Groundwork.TM Turing

/-- An exact run whose initial, intermediate and final configurations satisfy `good`. -/
inductive BoundedRun {C : Type} (f : C → Option C) (good : C → Prop) : C → ℕ → C → Prop
  | nil {a : C} : good a → BoundedRun f good a 0 a
  | cons {a b c : C} {n : ℕ} :
      good a → f a = some b → BoundedRun f good b n c → BoundedRun f good a (n + 1) c

namespace BoundedRun

variable {C D : Type} {f : C → Option C} {g : D → Option D} {good : C → Prop}
  {a b c : C} {m n : ℕ}

theorem one (ha : good a) (hab : f a = some b) (hb : good b) : BoundedRun f good a 1 b :=
  .cons ha hab (.nil hb)

theorem run (h : BoundedRun f good a n b) : Run f a n b := by
  induction h with
  | nil => rfl
  | cons _ hs _ ih => exact ⟨_, hs, ih⟩

theorem trans (h : BoundedRun f good a m b) (h' : BoundedRun f good b n c) :
    BoundedRun f good a (m + n) c := by
  induction h with
  | nil => simpa using h'
  | cons ha hs _ ih =>
    rw [Nat.add_right_comm]
    exact .cons ha hs (ih h')

theorem map {good' : D → Prop} (φ : C → D) (h : BoundedRun f good a n b)
    (hgood : ∀ x, good x → good' (φ x))
    (hstep : ∀ x y, f x = some y → g (φ x) = some (φ y)) :
    BoundedRun g good' (φ a) n (φ b) := by
  induction h with
  | nil ha => exact .nil (hgood _ ha)
  | cons ha hs _ ih => exact .cons (hgood _ ha) (hstep _ _ hs) ih

theorem mono {good' : C → Prop} (h : BoundedRun f good a n b) (hle : ∀ x, good x → good' x) :
    BoundedRun f good' a n b :=
  h.map id hle (fun _ _ hs => hs)

/-- Determinism and termination make the exhibited run cover every reachable configuration. -/
theorem all_reachable (h : BoundedRun f good a n b) (hhalt : f b = none)
    (hc : StateTransition.Reaches f a c) : good c := by
  induction h with
  | @nil a ha =>
    have hEval : a ∈ StateTransition.eval f a :=
      StateTransition.mem_eval.mpr ⟨.refl, hhalt⟩
    exact (StateTransition.eval_maximal hEval).mp hc ▸ ha
  | cons ha hs _ ih =>
    cases hc with
    | refl => exact ha
    | tail hp he =>
      exact ih hhalt (StateTransition.reaches₁_fwd (Relation.TransGen.tail' hp he)
        (Option.mem_def.mpr hs))

/-- Over a bounded number of steps, a bound on the growth of each step bounds the whole run. -/
theorem of_run_growth (measure : C → ℕ) (growth : ℕ)
    (hstep : ∀ x y, f x = some y → measure y ≤ measure x + growth)
    (h : Run f a n b) {B : ℕ} (hB : measure a + growth * n ≤ B) :
    BoundedRun f (fun x => measure x ≤ B) a n b := by
  induction n generalizing a with
  | zero =>
    change a = b at h
    subst b
    exact .nil (by simpa using hB)
  | succ n ih =>
    obtain ⟨y, hy, hrest⟩ := h
    refine .cons (by omega) hy (ih hrest ?_)
    have hg := hstep a y hy
    rw [Nat.mul_succ] at hB
    omega

end BoundedRun

section StackBounds

variable {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ Λ' σ : Type}

/-- Total number of symbols across all stacks. -/
def stackCells (S : ∀ k, List (Γ k)) : ℕ := Finset.sum Finset.univ (fun k => (S k).length)

private theorem stackCells_update (S : ∀ k, List (Γ k)) (k : K) (l : List (Γ k)) :
    stackCells (Function.update S k l) + (S k).length = stackCells S + l.length := by
  classical
  have split (U : ∀ k, List (Γ k)) :
      stackCells U = (U k).length + ∑ i ∈ Finset.univ.erase k, (U i).length :=
    (Finset.add_sum_erase Finset.univ (fun i => (U i).length) (Finset.mem_univ k)).symm
  have he : (∑ i ∈ Finset.univ.erase k, (Function.update S k l i).length) =
      ∑ i ∈ Finset.univ.erase k, (S i).length :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [split (Function.update S k l), split S, Function.update_self, he]
  omega

/-- Count the pushes in a statement tree, as in the S1 space skeleton. -/
def stmtPushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => stmtPushes q₁ + stmtPushes q₂
  | .goto _ | .halt => 0

/-- A fragment-specific constant bounding how many symbols one step can push. -/
def fragPushes (P : Frag Γ σ) : ℕ :=
  Finset.sum Finset.univ fun l => stmtPushes (P.m l)

theorem stepAux_cells_le (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stackCells (TM2.stepAux q v S).stk ≤ stackCells S + stmtPushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h := ih v (Function.update S k (f v :: S k))
    have he := stackCells_update S k (f v :: S k)
    simp only [List.length_cons] at he
    omega
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    have he := stackCells_update S k (S k).tail
    have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
    omega
  | load f q ih => exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ v S
    have h₂ := ih₂ v S
    cases hf : f v <;> simp only [TM2.stepAux, stmtPushes, hf, Bool.cond_true, Bool.cond_false] <;> omega
  | goto => simp [TM2.stepAux, stmtPushes]
  | halt => simp [TM2.stepAux, stmtPushes]

private theorem frag_step_cells_le (P : Frag Γ σ) (a b : TM2.Cfg Γ P.Λ σ)
    (h : TM2.step P.m a = some b) : stackCells b.stk ≤ stackCells a.stk + fragPushes P := by
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none => simp [TM2.step] at h
  | some l =>
    simp only [TM2.step, Option.some.injEq] at h
    subst b
    exact (stepAux_cells_le (P.m l) v S).trans (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun j => stmtPushes (P.m j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)) _)

/-- A fragment run with time bound `t` and absolute space bound `B`. -/
def WithinCells {τ : Type} (P : Frag Γ (Option τ)) (S : ∀ k, List (Γ k)) (t B : ℕ)
    (S' : ∀ k, List (Γ k)) : Prop :=
  ∃ n ≤ t, BoundedRun (TM2.step P.m) (fun c => stackCells c.stk ≤ B)
    ⟨some P.entry, none, S⟩ n ⟨none, none, S'⟩

namespace WithinCells

variable {τ : Type} {P Q : Frag Γ (Option τ)} {S S' S'' : ∀ k, List (Γ k)} {t t' B B' : ℕ}

theorem within (h : WithinCells P S t B S') : P.Within S t S' := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, h.run⟩

theorem mono (h : WithinCells P S t B S') (ht : t ≤ t') (hB : B ≤ B') :
    WithinCells P S t' B' S' := by
  obtain ⟨n, hn, hr⟩ := h
  exact ⟨n, hn.trans ht, hr.mono fun _ hc => hc.trans hB⟩

theorem of_within (h : P.Within S t S') (hB : stackCells S + fragPushes P * t ≤ B) :
    WithinCells P S t B S' := by
  obtain ⟨n, hn, hr⟩ := h
  exact ⟨n, hn, BoundedRun.of_run_growth (fun c => stackCells c.stk) (fragPushes P)
    (frag_step_cells_le P) hr
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _).trans hB)⟩

private theorem place_run {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ' → TM2.Stmt Γ Λ' σ}
    (ι : Λ → Λ') (e : Option Λ') (hM : ∀ l, M' (ι l) = place ι e (M l))
    {a b : TM2.Cfg Γ Λ σ} {n B : ℕ}
    (h : BoundedRun (TM2.step M) (fun c => stackCells c.stk ≤ B) a n b) :
    BoundedRun (TM2.step M') (fun c => stackCells c.stk ≤ B)
      (placeCfg ι e a) n (placeCfg ι e b) := by
  refine h.map (placeCfg ι e) (fun _ hx => hx) ?_
  intro a b hs
  obtain ⟨l, v, S⟩ := a
  cases l with
  | none => simp [TM2.step] at hs
  | some l =>
    simp only [TM2.step, Option.some.injEq] at hs
    simp only [placeCfg, Option.elim, Function.comp, TM2.step, hM, stepAux_place, hs]

/-- Sequencing shares the space bound and adds the time bounds. -/
theorem seq (h : WithinCells P S t B S') (h' : WithinCells Q S' t' B S'') :
    WithinCells (P.seq Q) S (t + t') B S'' := by
  obtain ⟨n, hn, hr⟩ := h
  obtain ⟨n', hn', hr'⟩ := h'
  exact ⟨n + n', Nat.add_le_add hn hn',
    (place_run (M' := (P.seq Q).m) Sum.inl (some (.inr Q.entry)) (fun _ => rfl) hr).trans
      (place_run (M' := (P.seq Q).m) Sum.inr none (fun _ => rfl) hr')⟩

theorem loop_exit {q : TM2.Stmt Γ Unit (Option τ)}
    (h : TM2.stepAux q none S = ⟨none, none, S'⟩)
    (ha : stackCells S ≤ B) (hb : stackCells S' ≤ B) :
    WithinCells (Frag.loop q P) S 1 B S' := by
  refine ⟨1, le_rfl, BoundedRun.one ha ?_ hb⟩
  simp only [TM2.step, Frag.loop, stepAux_place, h]
  rfl

/-- A loop iteration preserves the common space cap of the head, body and remaining run. -/
theorem loop_iter {q : TM2.Stmt Γ Unit (Option τ)} {S₁ S₂ : ∀ k, List (Γ k)}
    (h : TM2.stepAux q none S = ⟨some (), none, S₁⟩) (ha : stackCells S ≤ B)
    (hb : stackCells S₁ ≤ B) (hbody : WithinCells P S₁ t B S₂)
    (hrest : WithinCells (Frag.loop q P) S₂ t' B S') :
    WithinCells (Frag.loop q P) S (1 + t + t') B S' := by
  obtain ⟨n, hn, hr⟩ := hbody
  obtain ⟨n', hn', hr'⟩ := hrest
  have hhead : BoundedRun (TM2.step (Frag.loop q P).m) (fun c => stackCells c.stk ≤ B)
      ⟨some (Sum.inl ()), none, S⟩ 1 ⟨some (Sum.inr P.entry), none, S₁⟩ := by
    refine BoundedRun.one ha ?_ hb
    simp only [TM2.step, Frag.loop, stepAux_place, h]
    rfl
  exact ⟨1 + n + n', by omega,
    (hhead.trans
      (place_run (M' := (Frag.loop q P).m) Sum.inr (some (.inl ())) (fun _ => rfl) hr)).trans hr'⟩

end WithinCells

end StackBounds

end DLP.Space
