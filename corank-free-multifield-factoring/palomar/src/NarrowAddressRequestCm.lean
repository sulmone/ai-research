/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandBulkRequestCm

public section

/-! Read the original address from a field request. The physical
group guard requests a new rational census only when that address changes. -/
noncomputable section
namespace NarrowAddressRequestCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)
open BitYPre (eq_apply and_apply)
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 4600000
set_option compiler.extract_closed false

abbrev Address := ℕ×ℕ

@[expose] noncomputable def word (q : Address) := T.pair (num q.1) (num q.2)
@[expose] noncomputable def address {N : ℕ} (R : Request N) : Address := (R.s.Q,R.s.r)

@[expose] noncomputable def input {N : ℕ} (old : Option Address) (ctx : T) (R : Request N) : T :=
  .pair (old.elim .nil word) (Trial.request ctx R)

@[expose] noncomputable def changed {N : ℕ} (old : Option Address) (R : Request N) : Bool :=
  match old with
  | none => true
  | some a => !(decide (a.1=R.s.Q) && decide (a.2=R.s.r))

@[expose] noncomputable def output {N : ℕ} (ctx : T) (R : Request N) : T :=
  .pair (word (address R)) (Trial.request ctx R)

private noncomputable def body : T :=
  let remembered := T.arg.fst
  let job := T.arg.snd
  let tail := job.snd.fst.snd.snd.snd
  let Q := tail.fst
  let r := tail.snd.fst
  let sameQ := T.app (T.app eqCode remembered.fst) Q
  let sameR := T.app (T.app eqCode remembered.snd) r
  let same := T.app (T.app YPrograms.code.Bool.and sameQ) sameR
  let data := (Q.mk r).mk job
  let oldCase := T.branch same (.literal (.bit true)) (.literal (.bit false))
  data.mk (T.branch remembered (.literal (.bit true)) oldCase)

noncomputable def program : T := .pair body .nil
noncomputable def block := TreeIO.body program

@[expose] noncomputable def visits {N : ℕ} (R : Request N) := 100*(R.s.Q.size+R.s.r.size+6)

theorem counted {N : ℕ} (old : Option Address) (ctx : T) (R : Request N) :
    Call program (input old ctx R) (.pair (output ctx R) (.bit (changed old R))) (visits R) := by
  apply Call.body
  let ρ := TreeIO.frame body (input old ctx R) .nil
  have a : Within .arg ρ (input old ctx R) 2 := Within.arg
  let tail := a.right.right.left.right.right.right
  have Q : Within T.arg.snd.snd.fst.snd.snd.snd.fst ρ (num R.s.Q) 9 := tail.left
  have r : Within T.arg.snd.snd.fst.snd.snd.snd.snd.fst ρ (num R.s.r) 10 := tail.right.left
  have data := (Q.mk r).mk a.right
  cases h : old with
  | none =>
    subst old
    exact (data.mk (a.left.no Within.literal)).mono (j:=visits R) (by unfold visits; omega)
  | some p =>
    subst old
    have equal := and_apply (eq_apply a.left.left Q) (eq_apply a.left.right r)
    have boundedQ := min_le_right p.1.size R.s.Q.size
    have boundedr := min_le_right p.2.size R.s.r.size
    by_cases same : p=address R
    · have hQ : p.1=R.s.Q := congrArg Prod.fst same
      have hr : p.2=R.s.r := congrArg Prod.snd same
      rw [decide_eq_true hQ,decide_eq_true hr,Bool.true_and] at equal
      have mark : changed (some p) R=false := by
        change (!(decide (p.1=R.s.Q) && decide (p.2=R.s.r))) = false
        rw [decide_eq_true hQ,decide_eq_true hr]
        rfl
      rw [mark]
      exact (data.mk (a.left.yes (a:=T.literal (.bit true))
        (equal.yes (a:=T.literal (.bit true)) (Within.literal (y:=T.bit false))))).mono
        (j:=visits R) (by unfold visits; omega)
    · have result : (decide (p.1=R.s.Q) && decide (p.2=R.s.r))=false :=
        Bool.eq_false_iff.mpr (by
          intro both
          obtain ⟨uq,ur⟩ := Bool.and_eq_true_iff.mp both
          exact same (Prod.ext (of_decide_eq_true uq) (of_decide_eq_true ur)))
      rw [result] at equal
      have mark : changed (some p) R=true := by simp only [changed,result,Bool.not_false]
      rw [mark]
      exact (data.mk (a.left.yes (a:=T.literal (.bit true)) (equal.no (b:=T.literal (.bit false)) Within.literal))).mono (j:=visits R) (by unfold visits; omega)

theorem same {N : ℕ} (old : Option Address) (R : Request N) (h : old=some (address R)) :
    changed old R=false := by subst old; simp [changed,address]

theorem different {N : ℕ} (old : Option Address) (R : Request N) (h : old≠some (address R)) :
    changed old R=true := by
  cases old with
  | none=>rfl
  | some a =>
    by_cases hQ : a.1=R.s.Q
    · have hr : a.2≠R.s.r := fun eq=>h (congrArg some (Prod.ext hQ eq))
      simp [changed,hQ,hr]
    · simp [changed,hQ]

end NarrowAddressRequestCm

#print axioms NarrowAddressRequestCm.counted
