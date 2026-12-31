/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BitTapeDrawChain
public import BitTapeDrawBlock
import all BitTapeDrawChain
import all BitTapeDrawBlock

@[expose] public section

/-! Recover the actual stage boundary of a completed sequential run. -/
namespace DrawChainCutCm

open BitTape BitTape.Draw

variable {I Γ Q R : Type} [DecidableEq Q]
variable {P : Draw.Rule I Γ Q} {D : Draw.Rule I Γ R} {last : Q} {first : R}

inductive Cut (P : Draw.Rule I Γ Q) (D : Draw.Rule I Γ R) (last : Q) (first : R) :
    Q ⊕ R → Store I Γ → Q ⊕ R → Store I Γ → List Bool → ℕ → Prop where
  | front {a b : Q} {m s : Store I Γ} {u : List Bool} {n : ℕ}
      (ran : Draw.Runs P a m b s u n) : Cut P D last first (.inl a) m (.inl b) s u n
  | back {a b : R} {m s : Store I Γ} {u : List Bool} {n : ℕ}
      (ran : Draw.Runs D a m b s u n) : Cut P D last first (.inr a) m (.inr b) s u n
  | joined {a : Q} {b : R} {m middle s : Store I Γ} {u v : List Bool} {n k cap : ℕ}
      (front : Draw.Runs P a m last middle u n) (back : Draw.Runs D first middle b s v k)
      (paid : n+1+k≤cap) : Cut P D last first (.inl a) m (.inr b) s (u++v) cap

omit [DecidableEq Q] in
private theorem widened {a b : Q ⊕ R} {m s : Store I Γ} {u : List Bool} {n k : ℕ}
    (w : Cut P D last first a m b s u n) (more : n≤k) : Cut P D last first a m b s u k := by
  cases w with
  | front ran => exact .front (ran.mono more)
  | back ran => exact .back (ran.mono more)
  | joined a b c => exact .joined a b (c.trans more)

omit [DecidableEq Q] in
private theorem connected {a b c : Q ⊕ R} {m s t : Store I Γ} {u v : List Bool} {n k : ℕ}
    (x : Cut P D last first a m b s u n) (y : Cut P D last first b s c t v k) :
    Cut P D last first a m c t (u++v) (n+k) := by
  cases x with
  | front x =>
    cases y with
    | front y => exact .front (x.trans y)
    | joined y z fee =>
      simpa only [List.append_assoc] using Cut.joined (x.trans y) z (by omega : _≤n+k)
  | back x =>
    cases y with
    | back y => exact .back (x.trans y)
  | joined x tail paid =>
    cases y with
    | back z =>
      simpa only [List.append_assoc] using Cut.joined x (tail.trans z) (by omega : _≤n+k)

private def liftPC {A B : Type} (φ : A → B) (o : A × Store I Γ × List Bool) :=
  (φ o.1,o.2.1,o.2.2)

private theorem single_cut (a : Q ⊕ R) (m : Store I Γ) (coin : Bool) :
    let tick := Draw.step (Draw.chain P last D first) a m coin
    Cut P D last first a m tick.1 tick.2.1 tick.2.2 1 := by
  rcases a with q|r
  · by_cases finish : q=last
    · subst q
      have step : Draw.step (Draw.chain P last D first) (.inl last) m coin = (.inr first,m,[]) := by
        simp only [Draw.step,Draw.chain,Draw.idle,Draw.pureStep]
        rfl
      simp only [step]
      exact .joined (.refl _ _) (.refl _ _) (by decide)
    · have step : Draw.step (Draw.chain P last D first) (.inl q) m coin =
        liftPC (Sum.inl (β:=R)) (Draw.step P q m coin) := by
        simp only [Draw.step,Draw.chain,ite_eq_right finish,Draw.relabel,liftPC]
      rw [step]
      exact .front (Draw.Runs.single coin rfl)
  · have step : Draw.step (Draw.chain P last D first) (.inr r) m coin =
      liftPC (Sum.inr (α:=Q)) (Draw.step D r m coin) := rfl
    rw [step]
    exact .back (Draw.Runs.single coin rfl)

theorem separated {a b : Q ⊕ R} {m s : Store I Γ} {u : List Bool} {n : ℕ}
    (ran : Draw.Runs (Draw.chain P last D first) a m b s u n) : Cut P D last first a m b s u n := by
  induction ran with
  | refl q s => cases q <;> first | exact .front (.refl _ _) | exact .back (.refl _ _)
  | @single q s r t bits coin rule =>
    have step := single_cut (P:=P) (D:=D) (last:=last) (first:=first) q s coin
    dsimp only at step
    rw [rule] at step
    exact step
  | trans _ _ a b => exact connected a b
  | mono _ le all => exact widened all le

theorem completed {a : Q} {b : R} {m s : Store I Γ} {u : List Bool} {n : ℕ}
    (ran : Draw.Runs (Draw.chain P last D first) (.inl a) m (.inr b) s u n) :
    ∃ mid left right h k, Draw.Runs P a m last mid left h ∧
      Draw.Runs D first mid b s right k ∧ u=left++right ∧ h+1+k≤n := by
  cases separated ran with
  | joined front back cost => exact ⟨_,_,_,_,_,front,back,rfl,cost⟩

section Projection

variable {J : Type}

def read (p : Ports I J) (m : Store J Γ) : Store I Γ := fun i=>m (p.slot i)

omit [DecidableEq Q] in
private theorem projectStep (p : Ports I J) (a : Q) (m : Store J Γ) (coin : Bool) :
    let next := Draw.step (Draw.wire p P) a m coin
    Draw.step P a (read p m) coin=(next.1,read p next.2.1,next.2.2) := by
  have restored : p.put m (read p m)=m := by
    funext j
    cases owner : p.owner j with
    | none => exact p.untouched _ _ owner
    | some i =>
      have address := p.unique j i owner
      subst j
      exact p.read _ _ _
  have step := Draw.step_wire (P:=P) (q:=a) (m:=read p m) p m coin
  rw [restored] at step
  dsimp only
  rw [step]
  exact Prod.ext rfl (Prod.ext (by funext i; exact (p.read _ _ i).symm) rfl)

omit [DecidableEq Q] in
theorem projected (p : Ports I J) {a b : Q} {m s : Store J Γ} {u : List Bool} {n : ℕ}
    (h : Draw.Runs (Draw.wire p P) a m b s u n) : Draw.Runs P a (read p m) b (read p s) u n := by
  induction h with
  | refl a m => exact .refl _ _
  | @single a m b s u coin step =>
    have localStep := projectStep (P:=P) p a m coin
    dsimp only at localStep
    rw [step] at localStep
    exact .single coin localStep
  | trans _ _ a b => exact a.trans b
  | mono _ le a => exact a.mono le

omit [DecidableEq Q] in
theorem untouched (p : Ports I J) {a b : Q} {m s : Store J Γ} {u : List Bool} {n : ℕ}
    (h : Draw.Runs (Draw.wire p P) a m b s u n) (i : J) (off : p.owner i=none) : s i=m i := by
  induction h with
  | refl => rfl
  | @single a m b s u coin step =>
    have eq := congrArg (fun x : Q × Store J Γ × List Bool=>x.2.1 i) step
    simpa only [Draw.step,Draw.wire,update,Ports.put,off,Cmd.act] using eq.symm
  | trans _ _ a b => exact b.trans a
  | mono _ _ a => exact a

end Projection

end DrawChainCutCm

#print axioms DrawChainCutCm.completed
#print axioms DrawChainCutCm.projected
