/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateDescendantSlotCm
public import BandLowerDependenciesCm
public import BitYSparseMountList
public import Batteries.Tactic.OpenPrivate
import all CappedPrivateDescendantSlotCm
import all BandLowerDependenciesCm
import all BitYSparseMountList

public section

/-! Emit first-band requests from actual descendant atoms. -/
noncomputable section
namespace PrivateDescendantTagsCm

open BitTape BitXCode BitYCost
open BitYPrivate (listTree)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open BandLowerDependenciesCm (primes bounds)
open private loop loop_run rowFee from BandLowerDependenciesCm
open private factors_eq from CappedPrivateDescendantSlotCm

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2200000

variable {N : ℕ}

@[expose] def wordKeys (lo hi : ℕ) (word : Word) : List ℕ :=
  word.flatMap (fun a => primes lo hi a.rational)

@[expose] def recordKeys (lo hi : ℕ) (records : Records) : List ℕ :=
  records.flatMap (fun r => wordKeys lo hi r.2)

@[expose] def keys (lo hi : ℕ) : Outcome N Records → List ℕ
  | .row rows => recordKeys lo hi rows
  | _ => []

def wordFee (lo hi : ℕ) (word : Word) : ℕ :=
  word.foldr (fun a n => a.rational.length * rowFee lo hi + 22 * (primes lo hi a.rational).length + 60 + n) 8

def recordFee (lo hi : ℕ) (records : Records) : ℕ :=
  records.foldr (fun r n => wordFee lo hi r.2 + 22 * (wordKeys lo hi r.2).length + 50 + n) 8

private theorem vec_eq (xs : List ℕ) : BitYSparseMount.vec num xs = listTree num xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change T.pair (num x) (BitYSparseMount.vec num xs) = T.pair (num x) (listTree num xs)
    rw [ih]

private theorem append_list (xs ys : List ℕ) (env : T) :
    Within BitYSparseMount.appendBody
      (TreeIO.frame BitYSparseMount.appendBody (.pair (listTree num xs) (listTree num ys)) env)
      (listTree num (xs ++ ys)) (xs.length * 22 + 8) := by
  simpa only [vec_eq, BitYSparseCode.push, TreeIO.frame] using BitYSparseMount.append_run num xs ys env

private def join (a b : T) : T := .app (.lam BitYSparseMount.appendBody) (a.mk b)

private def wordBody : T :=
  let here := T.app ((T.literal loop).mk T.outer) T.arg.fst.snd.snd.fst
  .branch .arg (.literal .nil) (join here (.app .self T.arg.snd))

private theorem word_run (lo hi : ℕ) (word : Word) :
    Within wordBody (TreeIO.frame wordBody (Private.Log.wordTree word) (bounds lo hi))
      (listTree num (wordKeys lo hi word)) (wordFee lo hi word) := by
  induction word with
  | nil => exact (Within.arg.no Within.literal).mono (show _ ≤ 8 by decide)
  | cons a rest ih =>
    let env := TreeIO.frame wordBody (Private.Log.wordTree (a :: rest)) (bounds lo hi)
    have x : Within T.arg env (Private.Log.wordTree (a :: rest)) 2 := .arg
    have ctx : Within T.outer env (bounds lo hi) 3 := .outer
    have scan := loop_run lo hi a.rational
    rw [factors_eq] at scan
    have current := Within.app (Within.literal.mk ctx) x.left.right.right.left scan
    have tail := Within.app Within.self x.right ih
    have append := append_list (primes lo hi a.rational) (wordKeys lo hi rest) env
    have all := x.yes (a := T.literal .nil) (Within.app .lam (current.mk tail) append)
    exact all.mono (by simp only [wordFee, List.foldr_cons]; omega)

private def recordBody : T :=
  let here := T.app ((T.literal wordBody).mk T.outer) T.arg.fst.snd
  .branch .arg (.literal .nil) (join here (.app .self T.arg.snd))

private theorem records_run (lo hi : ℕ) (rs : Records) :
    Within recordBody (TreeIO.frame recordBody (Private.Log.recordsTree rs) (bounds lo hi))
      (listTree num (recordKeys lo hi rs)) (recordFee lo hi rs) := by
  induction rs with
  | nil => exact (Within.arg.no Within.literal).mono (show _ ≤ 8 by decide)
  | cons r rest ih =>
    let env := TreeIO.frame recordBody (Private.Log.recordsTree (r :: rest)) (bounds lo hi)
    have x : Within T.arg env (Private.Log.recordsTree (r :: rest)) 2 := .arg
    have ctx : Within T.outer env (bounds lo hi) 3 := .outer
    have current := Within.app (Within.literal.mk ctx) x.left.right (word_run lo hi r.2)
    have tail := Within.app Within.self x.right ih
    have append := append_list (wordKeys lo hi r.2) (recordKeys lo hi rest) env
    have all := x.yes (a := T.literal .nil) (Within.app .lam (current.mk tail) append)
    exact all.mono (by simp only [recordFee, List.foldr_cons]; omega)

@[expose] def input (lo hi i : ℕ) (o : Outcome N Records) : T :=
  .pair (bounds lo hi) (CappedPrivateDescendantSlotCm.output i o)

@[expose] def output (lo hi i : ℕ) (o : Outcome N Records) : T :=
  .pair (CappedPrivateDescendantSlotCm.output i o) (listTree num (keys lo hi o))

private def body : T :=
  let row := T.arg.snd
  let o := row.snd
  let tagged := T.app ((T.literal recordBody).mk T.arg.fst) o.snd
  let empty := (row.mk (.literal .nil)).mk (.literal (.bit false))
  .branch o.fst empty (.branch o.fst.snd ((row.mk tagged).mk (.literal (.bit false))) empty)

def program : T := .pair body .nil

def cost (lo hi : ℕ) : Outcome N Records → ℕ
  | .row rs => recordFee lo hi rs + 65
  | _ => 65

theorem counted (lo hi i : ℕ) (o : Outcome N Records) :
    Call program (input lo hi i o) (.pair (output lo hi i o) (.bit false)) (cost lo hi o) := by
  apply Call.body
  let env := TreeIO.frame body (input lo hi i o) .nil
  have x : Within T.arg env (input lo hi i o) 2 := .arg
  have encoded := x.right
  have outcome := encoded.right
  have empty := (encoded.mk (Within.literal (y := T.nil))).mk (Within.literal (y := T.bit false))
  cases o with
  | failed => exact (outcome.left.no empty).mono (show _ ≤ 65 by decide)
  | factor d proper => exact (outcome.left.yes (outcome.left.right.yes empty)).mono (show _ ≤ 65 by decide)
  | row rows =>
    have read := Within.app (Within.literal.mk x.left) outcome.right (records_run lo hi rows)
    have produced := (encoded.mk read).mk (Within.literal (y := T.bit false))
    exact (outcome.left.yes (outcome.left.right.no produced)).mono (by simp only [cost]; omega)

/-- A demand comes from an actual rational factor of a descendant. -/
theorem key_mem (lo hi p : ℕ) (rs : Records) :
    p ∈ recordKeys lo hi rs ↔ lo < p ∧ p ≤ hi ∧
      ∃ r ∈ rs, ∃ a ∈ r.2, ∃ e, (p,e) ∈ a.rational := by
  simp only [recordKeys, wordKeys, List.mem_flatMap, BandLowerDependenciesCm.prime_mem]
  constructor
  · rintro ⟨r, hr, a, ha, lo, hi, e, he⟩
    exact ⟨lo, hi, r, hr, a, ha, e, he⟩
  · rintro ⟨lo, hi, r, hr, a, ha, e, he⟩
    exact ⟨r, hr, a, ha, lo, hi, e, he⟩

end PrivateDescendantTagsCm

#print axioms PrivateDescendantTagsCm.counted
#print axioms PrivateDescendantTagsCm.key_mem
