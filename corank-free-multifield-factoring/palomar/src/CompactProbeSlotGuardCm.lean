/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeBook
public import Wave3GCompactProbeMount
public import BitYPreScan
import all BitYPreScan

public section

/-! A checked index walk on the serialized compact book. A missing
or misshapen cell returns false. An existing field may itself have
an empty probe vector. -/
noncomputable section
namespace CompactProbeSlotGuardCm

open BitXCode BitYCost BitTape
open BitTape.Probe.Cache (vec cons)
open NativeMixedLedger (FieldSlot)

@[expose] def paired : T → Bool
  | .nil => false
  | .pair _ _ => true

@[expose] def find : ℕ → T → Option T
  | 0, .pair _ (.pair value _) => some value
  | i + 1, .pair _ (.pair _ tail) => find i tail
  | _, _ => none

@[expose] def slot (i : ℕ) (book : T) : Option T :=
  match book with
  | .pair (.pair (.pair _ (.pair first rest)) .nil) .nil =>
    match i with
    | 0 => some first
    | j + 1 => find j rest
  | _ => none

@[expose] def packed : Option T → T
  | none => .pair .nil (.bit false)
  | some value => .pair value (.bit true)

private def closed : T := .literal (packed none)

private noncomputable def walk : T :=
  let idx := T.arg.fst
  let data := T.arg.snd
  let body := data.snd
  let found := T.mk body.fst (.literal (.bit true))
  let rest := T.app .self (.mk (.app predCode idx) body.snd)
  .branch data closed (.branch body closed (.branch idx found rest))

@[expose] def walkPrice : ℕ → ℕ
  | 0 => 30
  | i + 1 => walkPrice i + 15 * (i + 1).size + 80

private theorem walk_run (i : ℕ) (v env : T) :
    Within walk (TreeIO.frame walk (.pair (num i) v) env)
      (packed (find i v)) (walkPrice i) := by
  induction i generalizing v with
  | zero =>
    cases v with
    | nil => exact (Within.arg.right.no Within.literal).mono (by decide)
    | pair f body =>
      cases body with
      | nil => exact (Within.arg.right.yes (Within.arg.right.right.no Within.literal)).mono (by decide)
      | pair value tail =>
        exact (Within.arg.right.yes (Within.arg.right.right.yes
          (Within.arg.left.no (Within.arg.right.right.left.mk Within.literal)))).mono (by decide)
  | succ i ih =>
    cases v with
    | nil =>
      exact (Within.arg.right.no Within.literal).mono (by simp only [walkPrice]; omega)
    | pair f body =>
      cases body with
      | nil =>
        apply (Within.arg.right.yes (Within.arg.right.right.no Within.literal)).mono
        simp only [walkPrice]
        omega
      | pair value tail =>
        let ρ := TreeIO.frame walk (.pair (num (i + 1)) (.pair f (.pair value tail))) env
        have read : Within .arg ρ (.pair (num (i + 1)) (.pair f (.pair value tail))) 2 := Within.arg
        have dec := BitYPre.pred_visit read.left
        rw [Nat.add_sub_cancel] at dec
        have later := Within.app Within.self (dec.mk read.right.right.right) (ih tail)
        apply (read.right.yes (read.right.right.yes
          (Within.positive read.left (Nat.succ_pos _) later))).mono
        simp only [walkPrice]
        omega

private noncomputable def body : T :=
  let idx := T.arg.fst
  let book := T.arg.snd
  let inner := book.fst.fst
  let slots := inner.snd
  let first := T.mk slots.fst (.literal (.bit true))
  let next := T.app (.literal (.pair walk .nil)) (.mk (.app predCode idx) slots.snd)
  .branch book.snd (.branch book.fst.snd
    (.branch inner closed (.branch slots closed (.branch idx first next))) closed) closed

noncomputable def program : T := .pair body .nil

@[expose] def fee (i : ℕ) := walkPrice i + 15 * i.size + 70

/-- The actual compact-vector wrapper is checked before entering the
index walk. A failed shape or exhausted walk yields a closed flag. -/
theorem counted (i : ℕ) (book : T) :
    Call program (.pair (num i) book) (packed (slot i book)) (fee i) := by
  apply Call.body
  let env := TreeIO.frame body (.pair (num i) book) .nil
  have arg : Within .arg env (.pair (num i) book) 2 := Within.arg
  change Within body env (packed (slot i book)) (fee i)
  unfold body closed
  have right := arg.right.snd
  cases b : book with
  | nil =>
    simp only [slot]
    have whole := arg.right
    rw [b] at whole
    exact (whole.snd.no (whole.fst.snd.no (whole.fst.fst.no Within.literal))).mono (j := fee i)
      (by unfold fee; omega)
  | pair wrapped extra =>
    cases extra with
    | pair x y =>
      simp only [slot]
      rw [b] at right
      exact (right.yes Within.literal).mono (j := fee i) (by unfold fee; omega)
    | nil =>
      rw [b] at right
      have p := arg.right.fst.snd
      rw [b] at p
      cases wrapper : wrapped with
      | nil =>
        simp only [slot]
        rw [wrapper] at p
        have z := arg.right.fst.fst
        rw [b, wrapper] at z
        exact (right.no (p.no (z.no Within.literal))).mono (j := fee i) (by unfold fee; omega)
      | pair bank extra =>
        cases extra with
        | pair x y =>
          simp only [slot]
          rw [wrapper] at p
          exact (right.no (p.yes Within.literal)).mono (j := fee i) (by unfold fee; omega)
        | nil =>
          rw [wrapper] at p
          have inner := arg.right.fst.fst
          rw [b, wrapper] at inner
          cases h : bank with
          | nil =>
            simp only [slot]
            rw [h] at inner
            exact (right.no (p.no (inner.no Within.literal))).mono (j := fee i) (by unfold fee; omega)
          | pair _ data =>
            rw [h] at inner
            cases data with
            | nil =>
              simp only [slot]
              exact (right.no (p.no (inner.yes (inner.right.no Within.literal)))).mono (j := fee i)
                (by unfold fee; omega)
            | pair value rest =>
              cases i with
              | zero =>
                simp only [slot]
                exact (right.no (p.no (inner.yes (inner.right.yes
                  (arg.left.no (inner.right.left.mk Within.literal)))))).mono (j := fee 0) (by decide)
              | succ i =>
                simp only [slot]
                have dec := BitYPre.pred_visit arg.left
                rw [Nat.add_sub_cancel] at dec
                have recursed := Within.app Within.literal (dec.mk inner.right.right) (walk_run i rest .nil)
                have cost : walkPrice i ≤ walkPrice (i + 1) := by simp only [walkPrice]; omega
                exact (right.no (p.no (inner.yes (inner.right.yes
                  (Within.positive arg.left (Nat.succ_pos _) recursed))))).mono
                    (j := fee (i + 1)) (by unfold fee; omega)

theorem find_vec {n : ℕ} (f : Fin n → T) (i : Fin n) : find i.val (vec f) = some (f i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have view : vec f = cons (f 0) (vec fun j => f j.succ) := by
      rw [vec, List.ofFn_succ]
      rfl
    rw [view]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun x => f x.succ) j

theorem slot_bank {m : ℕ} (f : FieldSlot m → T) (i : FieldSlot m) :
    slot (NativeMixedLedger.slotID i) (.pair (.pair (BitTape.Probe.Cache.bank f) .nil) .nil) =
      some (f i) := by
  cases i with
  | none => rfl
  | some i => exact find_vec (fun j => f (some j)) i

end CompactProbeSlotGuardCm

#print axioms CompactProbeSlotGuardCm.counted
#print axioms CompactProbeSlotGuardCm.slot_bank
